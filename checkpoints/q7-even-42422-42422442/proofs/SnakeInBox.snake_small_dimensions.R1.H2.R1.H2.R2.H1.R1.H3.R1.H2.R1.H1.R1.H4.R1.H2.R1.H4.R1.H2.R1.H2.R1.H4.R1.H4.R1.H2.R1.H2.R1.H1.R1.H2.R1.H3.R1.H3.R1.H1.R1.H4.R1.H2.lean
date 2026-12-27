import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s30701 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277077) (lf 792724797103849504) (lf 155653)) (node (lf 53330676293661) (lf 1008901984982138926) (lf 53330676293661) (lf 53330676293661)) (node (lf 1548459) (lf 7895981169550786134046) (lf 1548459) (lf 1548459)) (node (lf 1007711) (lf 8456355912) (lf 1007711) (lf 1007711))) (node (node (lf 11476787339) (lf 3473729) (lf 7969930278730879074340) (lf 11476787339)) (node (lf 1417261) (lf 112161125810252) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 95662746484776) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 882795697320525860) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161207443) (lf 3408255) (lf 8560226107782356140102) (lf 14161207443)) (node (lf 4362477615) (lf 783709902878392344) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629957) (lf 864785694911365164) (lf 130306960629957) (lf 130306960629957)) (node (lf 1071986469458493610) (lf 1098955282677235724) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5972959257) (lf 783715955963707422) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 7084324429206577840156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 7896071253637961613364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805189939383) (lf 6789194530728616263694) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1107982273275625504) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 100066497462326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559213) (lf 810734802801426462) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 963886876946251860) (lf 6510321749) (lf 6510321749))) (node (node (lf 918820095354028164) (lf 3490125) (lf 8560262118987189125158) (lf 918820095354028164)) (node (lf 97318390292621) (lf 116559172321364) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661100425350) (lf 918839882200645672) (lf 117661100425350) (lf 117661100425350)) (node (lf 1876069) (lf 1044931880975925296) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626117) (lf 810737553325326360) (lf 9076861061328427384936) (lf 99516339626117)) (node (lf 12282405043) (lf 819738703521300504) (lf 12282405043) (lf 12282405043)) (node (lf 100948774286038799349235726) (lf 1008900882987483180) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906480301) (lf 7969786150348663422988) (lf 15906480301) (lf 15906480301))) (node (node (lf 221195) (lf 1008913529518686238) (lf 221195) (lf 221195)) (node (lf 9076626847213796245654) (lf 810733703289798684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 864791188845625398) (lf 119311441748167) (lf 119311441748167)) (node (lf 958521) (lf 7969885230639977381902) (lf 958521) (lf 958521)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 1044943972181000224) (lf 13221666949)) (node (lf 819750800901554310) (lf 918841539252813888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341879) (lf 963857187447832606) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 738675560569667598) (lf 1826911) (lf 1826911))) (node (node (lf 95667109314694) (lf 3539287) (lf 8560181059691454447664) (lf 95667109314694)) (node (lf 8707709976289488437388) (lf 8264843990133075312664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047094345) (lf 8456355880) (lf 7047094345) (lf 7047094345)) (node (lf 15906676901) (lf 1044949473161969744) (lf 15906676901) (lf 15906676901))) (node (node (lf 84022336846697872777953286) (lf 711654507528044572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337364) (lf 8265060162915189489688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 864786790799114286) (lf 1728595) (lf 1728595)) (node (lf 15906709713) (lf 8707800028486463782924) (lf 15906709713) (lf 15906709713))) (node (node (lf 990895282651873428) (lf 10939777064) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543157) (lf 963856087936204828) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 1008906378532208694) (lf 1777753) (lf 1777753)) (node (lf 16376365244) (lf 7674584206371291693076) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 13355901063) (lf 3522869) (lf 7674593222366639472676) (lf 13355901063)) (node (lf 3825541157) (lf 5235081283) (lf 3825541157) (lf 3825541157)) (node (lf 106115691389105) (lf 963857190132301854) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338137) (lf 96765278027808) (lf 6510338137) (lf 6510338137))) (node (node (lf 663565) (lf 3178857) (lf 9076843020541638803512) (lf 663565)) (node (lf 131403519221927) (lf 83567715876888) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 7896017206044386557996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 6493920523659648335884) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145159) (lf 107212853280796) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702322458773) (lf 7526983236581629083676) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1008901980485697582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 891790796242812942) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 954857684640227372) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565532897432) (lf 1008892086894460956) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709622509781) (lf 918839885556187200) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 6494001593950499291158) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 972868784883023904) (lf 1138821)) (node (lf 6510092321) (lf 819754099167117364) (lf 6510092321) (lf 6510092321)) (node (lf 1564827) (lf 6715398556030482104350) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 123153758814280) (lf 1827037) (lf 1827037))) (node (node (lf 1155085) (lf 3227973) (lf 9002947946860493013028) (lf 1155085)) (node (lf 33538393350181) (lf 117653516173347) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115941660810297348) (lf 95665967710248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163))) (node (node (lf 46732801155093) (lf 3539327) (lf 8560262136579375169606) (lf 46732801155093)) (node (lf 4362477609) (lf 783709906502271000) (lf 4362477609) (lf 4362477609)) (node (lf 8117504253868195217548) (lf 963864884029227052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639370194860933164) (lf 6789140486433576091660) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 119307280507029) (lf 819741998096760862) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091751) (lf 7822194192156302082076) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 954862082686779444) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 7969786151448175050766) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 172037) (lf 3178789) (lf 1044936275599491104) (lf 172037)) (node (lf 810742502000967812) (lf 954863187500105782) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685058205) (lf 8264961087021922041886) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 96767426125872) (lf 6241820701) (lf 6241820701))) (node (node (lf 918828892453707908) (lf 3440975) (lf 7231952435987167510576) (lf 918828892453707908)) (node (lf 103915728511141) (lf 117656200593475) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 1008911876090232872) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 1107982275759226928) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230220957885309074) (lf 878307490654584856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308953267) (lf 7822284261949826400280) (lf 16308953267) (lf 16308953267)) (node (lf 44535523156041) (lf 7527082325669036064814) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291503) (lf 9076590794773249785868) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 94568939094056) (lf 1269899) (lf 1269899)) (node (lf 35737953558581) (lf 8264961085922410414108) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653084887) (lf 7896071254737473241142) (lf 135804653084887) (lf 135804653084887)) (node (lf 860249) (lf 9076734911060837531662) (lf 860249) (lf 860249)))) (node (node (node (lf 188423) (lf 3522861) (lf 1044949469739221024) (lf 188423)) (node (lf 8486322024707295297670) (lf 954868679756505152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 7822338308443889827870) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 882790748645785614) (lf 6510338079) (lf 6510338079))) (node (node (lf 122893) (lf 3440987) (lf 9076770958549554233392) (lf 122893)) (node (lf 61026184060943) (lf 7084261376612771282968) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181279307) (lf 117656200593448) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 1108015258960576620) (lf 7449944167) (lf 7449944167))) (node (node (lf 87421443301523) (lf 107212853018652) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740181) (lf 1008889885857792024) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 7896071250339426730030) (lf 14430150867) (lf 14430150867)) (node (lf 130857723298000) (lf 9076770938758344933388) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 18144022421519) (lf 878297596391964716) (lf 18144022421519) (lf 18144022421519)) (node (lf 35737953443865) (lf 7822338307344378200092) (lf 35737953443865) (lf 35737953443865)) (node (lf 48934106603545) (lf 8265105215404137693238) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457101795695841518534718) (lf 9076861015148939018260) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335879) (lf 3473719) (lf 7674638258362913259556) (lf 335879)) (node (lf 7046832169) (lf 117653516124227) (lf 7046832169) (lf 7046832169)) (node (lf 106115624304824) (lf 864785690750451752) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510223393) (lf 107762541953056) (lf 6510223393) (lf 6510223393))) (node (node (lf 401441) (lf 3244397) (lf 7969885260326791331908) (lf 401441)) (node (lf 131403384938639) (lf 83571339755544) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 7527091331768779194412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 6493929530858903093260) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026202252887867526) (lf 89620667285532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 8264852999531353325596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 8265105211006091182126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662517) (lf 1062927584633028622) (lf 16443662517) (lf 16443662517))) (node (node (lf 53328528793629) (lf 1008900880973979692) (lf 53328528793629) (lf 53328528793629)) (node (lf 499739) (lf 86866250760222) (lf 499739) (lf 499739)) (node (lf 123159866687700) (lf 105561572622400) (lf 123159866687700) (lf 123159866687700)) (node (lf 3383707) (lf 8560181045397803286550) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 828759092217905184) (lf 1138823)) (node (lf 1351843) (lf 918841538447507508) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 783713201815928862) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 8265096220299510841420) (lf 1827027) (lf 1827027))) (node (node (lf 42334217805837) (lf 3211591) (lf 9076861023945032040484) (lf 42334217805837)) (node (lf 59927477723173) (lf 123151745400899) (lf 59927477723173) (lf 59927477723173)) (node (lf 1026937276495052932) (lf 864791188308672552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 891803996086911014) (lf 1892547) (lf 1892547))) (node (node (lf 86321931657363) (lf 878287699444989976) (lf 9076861042636729712710) (lf 86321931657363)) (node (lf 12953460909) (lf 810731501045317656) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 7896125292435443646508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941739) (lf 6494001588452941152268) (lf 1941739) (lf 1941739))) (node (node (lf 118757524684948) (lf 86866250981406) (lf 118757524684948) (lf 118757524684948)) (node (lf 135802102669463) (lf 7084333436405832597532) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 8265060178308352278580) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913385) (lf 7674674275065304383502) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 1107986671322202144) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 100066497904694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548445) (lf 864777995108745246) (lf 1548445) (lf 1548445)) (node (lf 1843421) (lf 85221546655756) (lf 1843421) (lf 1843421))) (node (node (lf 5301854223) (lf 3391829) (lf 9076626843361478115376) (lf 5301854223)) (node (lf 130304007577741) (lf 702645107438092312) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416071) (lf 116553870278696) (lf 5436416071) (lf 5436416071)) (node (lf 7852564517) (lf 1107986671658254392) (lf 7852564517) (lf 7852564517))) (node (node (lf 30238650343447) (lf 107212584894488) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140480991253) (lf 918817891968155672) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 810743598894448686) (lf 5436465225) (lf 5436465225)) (node (lf 16040911023) (lf 7969876222341210996748) (lf 16040911023) (lf 16040911023))) (node (node (lf 85835946946058649289785356) (lf 105564055535656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35737953558569) (lf 864776895597117468) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415255) (lf 100060793208886) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872483031964266987576) (lf 9076861011850404134926) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 1108004263508508704) (lf 4764852231)) (node (lf 57727112241189) (lf 1008911876090232867) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292319) (lf 954849988058923038) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 972862741193359374) (lf 8523604047) (lf 8523604047))) (node (node (lf 270351) (lf 3318163) (lf 7674728341350577111096) (lf 270351)) (node (lf 91276186993368266130636814) (lf 7895918115857467949080) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 783720897994670124) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 7231763265011608305676) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615582834823) (lf 810733699330375708) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322573461) (lf 954846692342661144) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 95662746697774) (lf 1744981) (lf 1744981)) (node (lf 130857454665904) (lf 6789077437138304417806) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 86441664369572614550798350) (lf 864785697394393132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115288719541) (lf 954848888547295260) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401625) (lf 954868679756546112) (lf 5973401625) (lf 5973401625)) (node (lf 794689) (lf 882787994900365334) (lf 794689) (lf 794689)))) (node (node (node (lf 598041) (lf 3391803) (lf 9076590807967389319204) (lf 598041)) (node (lf 3154468875) (lf 10939777096) (lf 3154468875) (lf 3154468875)) (node (lf 565315) (lf 963864884028997672) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 118755510911008) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10035389090458612383756) (lf 3539315) (lf 8560226106682844512324) (lf 10035389090458612383756)) (node (lf 8781505959783715651726) (lf 7527046284777389129752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 8264961094718503436332) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638249700) (lf 828739301008474124) (lf 15638249700) (lf 15638249700))) (node (node (lf 1677910037) (lf 963877533110681628) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 864776894657396764) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 819754093060210740) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 6493992582353198022670) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 4362346527) (lf 810743601377476654) (lf 4362346527) (lf 4362346527)) (node (lf 1007679) (lf 1008893184392364062) (lf 1007679) (lf 1007679)) (node (lf 123159866671256) (lf 8265105220901695832128) (lf 123159866671256) (lf 123159866671256)) (node (lf 3326217) (lf 9076870023447705403414) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 972874282441244704) (lf 1204363)) (node (lf 1351717) (lf 98966986276916) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 7084360459103108497438) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 116556688949326) (lf 1728667) (lf 1728667))) (node (node (lf 112710479093893) (lf 3375437) (lf 8707655927592038826022) (lf 112710479093893)) (node (lf 90673421184014633310388236) (lf 963886874261880899) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98530627489893313900199942) (lf 963870381587218472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925283) (lf 882802294390292528) (lf 1925283) (lf 1925283))) (node (node (lf 99516339658901) (lf 774708756306296856) (lf 9076843033735778336848) (lf 99516339658901)) (node (lf 3557187603) (lf 7084369463003828371480) (lf 3557187603) (lf 3557187603)) (node (lf 61028197556295) (lf 1008900880974069804) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941709) (lf 6789194529629104635916) (lf 1941709) (lf 1941709))) (node (node (lf 1269787) (lf 107212987547678) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 8265096207105371308084) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815065) (lf 7969876223440722624526) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 1044942872669356064) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 105557948653632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592287) (lf 864777998329970718) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 936833944040112140) (lf 14832803997) (lf 14832803997))) (node (node (lf 96217938911371) (lf 3359063) (lf 8560172052492199690288) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 702645109585575960) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416069) (lf 112155421147176) (lf 5436416069) (lf 5436416069)) (node (lf 15638241477) (lf 1044942876092203076) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832446984211) (lf 89620399243288) (lf 47832446984211) (lf 47832446984211)) (node (lf 64325255864357) (lf 1008889885857742872) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 7822239238048180518958) (lf 6510223437) (lf 6510223437)) (node (lf 16040960177) (lf 7969885229540465754124) (lf 16040960177) (lf 16040960177))) (node (node (lf 85837127663780156267462668) (lf 13086818344) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655849) (lf 864776898818342940) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 918834384776822838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443613405) (lf 828743699054985236) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 1108016358136594464) (lf 10134610055)) (node (lf 57728185999399) (lf 105561572532288) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362543153) (lf 7896161313535881281566) (lf 4362543153) (lf 4362543153)) (node (lf 15101321375) (lf 738675561106538518) (lf 15101321375) (lf 15101321375))) (node (node (lf 5436088335) (lf 3514795) (lf 8560181064089500958776) (lf 5436088335)) (node (lf 97318524510375) (lf 783709901133512728) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921925) (lf 8264925065921484406828) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 8559928838321111941132) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782145171) (lf 864780749122306076) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 6346391615862070296604) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 7822338317239982850094) (lf 64327403610181) (lf 64327403610181)) (node (lf 111830139851395719213236274) (lf 747675606019473422) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 855771350710796430) (lf 107213927022636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845495992472) (lf 7896161312436369653788) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973385241) (lf 918839882334961728) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 1044917583901622294) (lf 3219847) (lf 3219847)))) (node (node (node (lf 80396297311661228071944203) (lf 3522875) (lf 9076626836764408348708) (lf 80396297311661228071944203)) (node (lf 11745452171) (lf 112163272900684) (lf 11745452171) (lf 11745452171)) (node (lf 1614019) (lf 819750793317302312) (lf 1614019) (lf 1614019)) (node (lf 123709958062288) (lf 135248185573408) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 10134659219) (lf 3187075) (lf 9076770969544670511172) (lf 10134659219)) (node (lf 26941189365801) (lf 774702707247513624) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510062301381) (lf 864785691690139692) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 972854491231813644) (lf 15906726059) (lf 15906726059))) (node (node (lf 2214797333) (lf 85770363232284) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 1008892084880736284) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007206549) (lf 864790089333997620) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800631) (lf 9076536752677232869390) (lf 8523800631) (lf 8523800631))) (node (node (lf 35736342732825) (lf 107214061240366) (lf 35736342732825) (lf 35736342732825)) (node (lf 1007659) (lf 7084324430306089467934) (lf 1007659) (lf 1007659)) (node (lf 1007709) (lf 954875276826345544) (lf 1007709) (lf 1007709)) (node (lf 3408145) (lf 936838887815544864) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 286739) (lf 3162391) (lf 828753594659684384) (lf 286739)) (node (lf 4362346521) (lf 1008901980485607470) (lf 4362346521) (lf 4362346521)) (node (lf 1548443) (lf 8264916051025648255006) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 1008922871206674504) (lf 680011) (lf 680011))) (node (node (lf 13624270987) (lf 3547567) (lf 8560226089090658467876) (lf 13624270987)) (node (lf 26941055131685) (lf 112158642372675) (lf 26941055131685) (lf 26941055131685)) (node (lf 55531042086981) (lf 954858784151683112) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 891802896575283236) (lf 1892581) (lf 1892581))) (node (node (lf 1220629) (lf 3441023) (lf 8707800060372300988486) (lf 1220629)) (node (lf 35737416605737) (lf 7527055291976643887128) (lf 35737416605737) (lf 35737416605737)) (node (lf 121509793800333) (lf 918828887084433452) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1107962482066194444) (lf 1941613) (lf 1941613))) (node (node (lf 5973155865) (lf 810737553727979550) (lf 5973155865) (lf 5973155865)) (node (lf 101717107957927) (lf 774704902646890524) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 8265006135112823734324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259798) (lf 7231916388498450808846) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 882806686598234144) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 100060390514742) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559197) (lf 819741998432305182) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 1008922873220038740) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828891447050372) (lf 3539277) (lf 8781623047872106397734) (lf 918828891447050372)) (node (lf 130304007577771) (lf 116556688949315) (lf 130304007577771) (lf 130304007577771)) (node (lf 126457193447558) (lf 105558351282216) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315726437) (lf 1071953478740197424) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136348821) (lf 819744752580083736) (lf 9076870070726705397868) (lf 117110136348821)) (node (lf 12148170899) (lf 864774696171208728) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 6715425586424339398702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 8560081960708442816524) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 89620801896478) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 7527136373262611120182) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852597337) (lf 8560181040999756775438) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13221798021) (lf 3440941) (lf 1071965570347876384) (lf 13221798021)) (node (lf 1035927981531652258) (lf 105564055650368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4228243487) (lf 1008893184392626206) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 738668412469018638) (lf 6510338135) (lf 6510338135))) (node (node (lf 95668115988618) (lf 3178841) (lf 9076689893756261417008) (lf 95668115988618)) (node (lf 1433647) (lf 702645113209454616) (lf 1433647) (lf 1433647)) (node (lf 7047159881) (lf 1008922871206674472) (lf 7047159881) (lf 7047159881)) (node (lf 16443547845) (lf 1071971070926241872) (lf 16443547845) (lf 16443547845))) (node (node (lf 84023517438318590189256710) (lf 878288799225069596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025196665124454420) (lf 918817895323631640) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 7527136368864564609070) (lf 5839167571) (lf 5839167571)) (node (lf 15906709681) (lf 8781587004781436207116) (lf 15906709681) (lf 15906709681))) (node (node (lf 990895282651873420) (lf 8456265768) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 31339638497305) (lf 1008892084880998428) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348821) (lf 100064014483510) (lf 53332287348821) (lf 53332287348821)) (node (lf 15839494332) (lf 6494001592850987663380) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 7969741127546529169444) (lf 13356032135)) (node (lf 57728185999397) (lf 13086867528) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115557171377) (lf 1008893186406088734) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321745) (lf 101165472088096) (lf 6510321745) (lf 6510321745))) (node (node (lf 3288604685) (lf 3211625) (lf 9076861034940148318264) (lf 3288604685)) (node (lf 105015240155279) (lf 83568118530072) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 8264952087519248678956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 7969660049559096819724) (lf 16040911015) (lf 16040911015))) (node (node (lf 6715326495144419672198) (lf 918823944650850332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6936804533563976614036) (lf 711654508266242076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 95665967972398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 936826793187606542) (lf 2007157) (lf 2007157))) (node (node (lf 18144022470681) (lf 954870334929666092) (lf 18144022470681) (lf 18144022470681)) (node (lf 105565532881048) (lf 774706000279437342) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311441764505) (lf 954868679756595264) (lf 119311441764505) (lf 119311441764505)) (node (lf 3482023) (lf 9076545764274534137878) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1044926379994693664) (lf 1204357)) (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 7084333437505344225310) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 954875276826361932) (lf 1810643) (lf 1810643))) (node (node (lf 3020136461) (lf 3293509) (lf 9076734923155465437220) (lf 3020136461)) (node (lf 26941055082509) (lf 117653516173379) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964839618) (lf 864790088797028392) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876131) (lf 1107975678689460260) (lf 1876131) (lf 1876131))) (node (node (lf 46732801187861) (lf 3277185) (lf 9076770970644182138950) (lf 46732801187861)) (node (lf 106114751783085) (lf 6715425574329711493144) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 1008900880974020652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 7674584201973245181964) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119309428007063) (lf 864780749256523806) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505339063) (lf 7895981168451274506268) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254343) (lf 963869282075738164) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805122822326) (lf 8560081961807954444302) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 303109) (lf 3195173) (lf 1062950674377408544) (lf 303109)) (node (lf 1026919682631049378) (lf 963877534855512118) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548469) (lf 819742002056183838) (lf 1548469) (lf 1548469)) (node (lf 6241755165) (lf 698136016963354636) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3457359) (lf 7674674293757002055728) (lf 1171471)) (node (lf 97318390243469) (lf 117660831432790) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 105561572507688) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1107982273611743280) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822230218758660702340) (lf 83567716098072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 7896071238244798824472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 810743595673223214) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438094895) (lf 7674674273965792755724) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1286173) (lf 95668450738216) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 819740902544556060) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 8265006136212335362102) (lf 122610110881943) (lf 122610110881943)) (node (lf 860217) (lf 8560262105793049591822) (lf 860217) (lf 860217)))) (node (node (node (lf 319495) (lf 3359023) (lf 1071971067906097184) (lf 319495)) (node (lf 26940786663461) (lf 954870336271843392) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575599) (lf 7896125284738862252062) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 882783600545136654) (lf 6376054863) (lf 6376054863))) (node (node (lf 2214715405) (lf 3473755) (lf 9076861030542101807152) (lf 2214715405)) (node (lf 34637770711055) (lf 711652308840333336) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181295691) (lf 123153758814248) (lf 7181295691) (lf 7181295691)) (node (lf 7047274567) (lf 639588115048153100) (lf 7047274567) (lf 7047274567))) (node (node (lf 87421443301511) (lf 774708756574732316) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702591025331) (lf 83571340066840) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 8265006131814288850990) (lf 14295916691) (lf 14295916691)) (node (lf 130857723297968) (lf 9076861010750892507148) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 86440483642843358226989070) (lf 810742501865848876) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362543145) (lf 7896125283639350624284) (lf 4362543145) (lf 4362543145)) (node (lf 6510288983) (lf 1008906380545622070) (lf 6510288983) (lf 6510288983)) (node (lf 1040481) (lf 747680004065984534) (lf 1040481) (lf 1040481)))) (node (node (node (lf 598023) (lf 3506487) (lf 7969786163542802956324) (lf 598023)) (node (lf 7046897705) (lf 117660831105096) (lf 7046897705) (lf 7046897705)) (node (lf 106115624304816) (lf 94562832187432) (lf 106115624304816) (lf 106115624304816)) (node (lf 106389051217826615441096736) (lf 107760394469408) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 663585) (lf 3162479) (lf 8560181070686570725444) (lf 663585)) (node (lf 7010555477762724118670) (lf 6420241640352802766872) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 819749695416352812) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 738667307118886924) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900678) (lf 85767142006812) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 711654511487467548) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 963865986225324078) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443547861) (lf 1071934784021987342) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214846489) (lf 94568939765804) (lf 2214846489) (lf 2214846489)) (node (lf 1007677) (lf 918821190502776862) (lf 1007677) (lf 1007677)) (node (lf 1008925627905638552) (lf 7896161332227578953792) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178761) (lf 8560262110191096102934) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 882802288551657504) (lf 1204359)) (node (lf 1368227) (lf 954862082686738484) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 7895990176750040891422) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 954875279644983372) (lf 1827019) (lf 1827019))) (node (node (lf 95118293049483) (lf 3260743) (lf 6789194543922755797030) (lf 95118293049483)) (node (lf 59926403915789) (lf 10939777102) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 100060390408232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 936839992360697894) (lf 1892515) (lf 1892515))) (node (node (lf 99516071190675) (lf 711652308504789016) (lf 8560262142076933308496) (lf 99516071190675)) (node (lf 105564995961004) (lf 7896017195049270280216) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028331806791) (lf 8265060173910305767468) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726061) (lf 6789149493632830849036) (lf 15906726061) (lf 15906726061))) (node (node (lf 972878684850667668) (lf 107212987498526) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 100617327796375) (lf 783712101901647900) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 918833288486420532) (lf 52232641372183) (lf 52232641372183)) (node (lf 974953) (lf 8560117990604973473806) (lf 974953) (lf 974953)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 891820483057057824) (lf 2483200005)) (node (lf 1368103) (lf 100064014393398) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 7822284265248361283614) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 76974068596748) (lf 15101304989) (lf 15101304989))) (node (node (lf 5301985295) (lf 3424597) (lf 7305793455477668479024) (lf 5301985295)) (node (lf 103915460010125) (lf 6346382606463792283672) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286983) (lf 117653516124200) (lf 5973286983) (lf 5973286983)) (node (lf 6778560549) (lf 891820488761327684) (lf 6778560549) (lf 6778560549))) (node (node (lf 47830836387863) (lf 954846689523949592) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987412517) (lf 83568118792216) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223439) (lf 819750794525327406) (lf 6510223439) (lf 6510223439)) (node (lf 131407344877742) (lf 8560172032700990390284) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 85837127537679366701088780) (lf 105557613084712) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35737953558553) (lf 7822284264148849655836) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 963870381587365942) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 9076870019049658892302) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3522863) (lf 1062977062656868384) (lf 2617434119)) (node (lf 3288670247) (lf 1008911880586788928) (lf 3288670247) (lf 3288670247)) (node (lf 12819226783) (lf 963857187447881758) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1044920335231418382) (lf 6375989279) (lf 6375989279))) (node (node (lf 401423) (lf 3375457) (lf 8560172056890246201400) (lf 401423)) (node (lf 91277957943850287122169894) (lf 8264852997332330070040) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 7527055302971760164908) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 7305550241306580729868) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782161559) (lf 878300893853155356) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447589) (lf 8265105198911463276568) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369477) (lf 963865983540854830) (lf 48933972369477) (lf 48933972369477)) (node (lf 129757943038128) (lf 8559964868217642598414) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 86441664369572064459407374) (lf 864785690951942188) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107974297) (lf 963856087936253980) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288981) (lf 963875879145504832) (lf 6510288981) (lf 6510288981)) (node (lf 211114689036352) (lf 891795194289324054) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 598057) (lf 3440955) (lf 7674674287159932289060) (lf 598057)) (node (lf 11745468587) (lf 8456306755) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 1008900880973791272) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 127553751547936) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1204243) (lf 3252619) (lf 8707800059272789360708) (lf 1204243)) (node (lf 8781505959783715618958) (lf 774702704026288152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 819749698637578284) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 882782497342226444) (lf 7449976939) (lf 7449976939))) (node (node (lf 2214797335) (lf 1008895937198424092) (lf 2214797335) (lf 2214797335)) (node (lf 65424767508519) (lf 85766739132444) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 7527091336166825705524) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 6789140487533087719438) (lf 2023543) (lf 2023543))) (node (node (lf 6509830175) (lf 819750800632234030) (lf 6509830175) (lf 6509830175)) (node (lf 417835) (lf 86869874638878) (lf 417835) (lf 417835)) (node (lf 778333) (lf 963875881829974080) (lf 778333) (lf 778333)) (node (lf 3358987) (lf 747687700647411744) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1335435) (lf 3522845) (lf 1044931877552914464) (lf 1335435)) (node (lf 29140078370853) (lf 98964502765620) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074909) (lf 810734799177547806) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 117656200593486) (lf 1663131) (lf 1663131))) (node (node (lf 112711552835717) (lf 3391821) (lf 9076590809066900946982) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 963886881576763476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217785703672605851654) (lf 1008906378532012072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 891809493645049904) (lf 1990851) (lf 1990851))) (node (node (lf 117108525703317) (lf 878296495538143256) (lf 9076861048134287851600) (lf 117108525703317)) (node (lf 7717953587) (lf 819738699897421848) (lf 7717953587) (lf 7717953587)) (node (lf 61029271330887) (lf 94566456344620) (lf 61029271330887) (lf 61029271330887)) (node (lf 1941677) (lf 7231916387398939181068) (lf 1941677) (lf 1941677))) (node (node (lf 237595) (lf 963857187447791646) (lf 237595) (lf 237595)) (node (lf 7010591510958326464662) (lf 783712105525526556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 954862085505450036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 8560172033800502018062) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 1107993268392067104) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 107215269199936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523358271) (lf 918821190503039006) (lf 8523358271) (lf 8523358271)) (node (lf 1810637) (lf 698139315632504846) (lf 1810637) (lf 1810637))) (node (node (lf 96217938911367) (lf 3408215) (lf 9076680886557006659632) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 7526974227183351070744) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286981) (lf 1008918473160097832) (lf 5973286981) (lf 5973286981)) (node (lf 15638241445) (lf 1107993270875504708) (lf 15638241445) (lf 15638241445))) (node (node (lf 30238650327047) (lf 83571339976728) (lf 30238650327047) (lf 30238650327047)) (node (lf 64324987297813) (lf 83571340017688) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 7896026214343152943150) (lf 6510223433) (lf 6510223433)) (node (lf 16040927441) (lf 8781541968785162420236) (lf 16040927441) (lf 16040927441))) (node (node (lf 103914386137229) (lf 123156241842216) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825655833) (lf 918820090991411228) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 8265060179407863906358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443613373) (lf 972858889278324756) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 1108019656671526944) (lf 11208351879)) (node (lf 7046766631) (lf 107215269642304) (lf 7046766631) (lf 7046766631)) (node (lf 4362543137) (lf 8265096195010743402526) (lf 4362543137) (lf 4362543137)) (node (lf 14967038111) (lf 90170355646496) (lf 14967038111) (lf 14967038111))) (node (node (lf 5436219407) (lf 3162467) (lf 8560226100085774745656) (lf 5436219407)) (node (lf 97318524510351) (lf 810731499300388888) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710789) (lf 783720901618548780) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 8781289767206029213708) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488007) (lf 864776894858919964) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025301) (lf 6420178592157042720796) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 8265060175009817395246) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 792711602964267022) (lf 16577896691) (lf 16577896691))) (node (node (lf 999886538786652302) (lf 918828892922937388) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105565532897460) (lf 8265096193911231774748) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288921) (lf 7822338327135587500096) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 1107967979624333334) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597722763) (lf 3350935) (lf 7674728330355460833316) (lf 9597722763)) (node (lf 15772016811) (lf 954875276826345539) (lf 15772016811) (lf 15772016811)) (node (lf 1630403) (lf 864786790262095912) (lf 1630403) (lf 1630403)) (node (lf 123709823844560) (lf 747687708499165220) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 12013707411) (lf 3219847) (lf 9076843027138708570180) (lf 12013707411)) (node (lf 35737416622125) (lf 6641611576436974796824) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 7822284272944942678060) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1044912086343483404) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825410069) (lf 107212853723164) (lf 3825410069) (lf 3825410069)) (node (lf 65424633159703) (lf 85770363011100) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 7527136372163099492404) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 6494001589552452780046) (lf 7986667575) (lf 7986667575))) (node (node (lf 53328528777241) (lf 918829992434565166) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558540946620442) (lf 774706002158518302) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 1008918473160097864) (lf 761883) (lf 761883)) (node (lf 3457297) (lf 1044925280483049504) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 891803990382395424) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 95668451393582) (lf 6509830169) (lf 6509830169)) (node (lf 1564851) (lf 774706005782396958) (lf 1564851) (lf 1564851)) (node (lf 1007699) (lf 116556688949320) (lf 1007699) (lf 1007699))) (node (node (lf 13624500363) (lf 3178821) (lf 8707800041680603316260) (lf 13624500363)) (node (lf 24741897609229) (lf 112163273293900) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734412128261) (lf 963865983540641832) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 936838892849070116) (lf 1925349) (lf 1925349))) (node (node (lf 29139004497941) (lf 3473791) (lf 9002947965552190685254) (lf 29139004497941)) (node (lf 3288703017) (lf 783709903281045528) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 94563235069996) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930564993069) (lf 6125057699778824273932) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 84628054252200188107210772) (lf 810734798842003486) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107957911) (lf 7527046286976412385308) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 864790092957876276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259766) (lf 7305703364793423233038) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1089541) (lf 3490079) (lf 891813885987192864) (lf 1089541)) (node (lf 99517413499013) (lf 107214598111286) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581245) (lf 819741998834958366) (lf 1581245) (lf 1581245)) (node (lf 6510321693) (lf 1008923972731666518) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828892453707914) (lf 3359055) (lf 9076770953051996094502) (lf 918828892453707914)) (node (lf 130303739125925) (lf 116561319805012) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575395639430) (lf 954868679756480552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 1098975076504469552) (lf 7852597349) (lf 7852597349))) (node (node (lf 6641530511650192507012) (lf 864780748853870616) (lf 9076897092324469669996) (lf 6641530511650192507012)) (node (lf 16308936883) (lf 7527136356769936703512) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644899552838074382) (lf 7084360467899201519662) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 8707655913298387664908) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302683) (lf 86869874860062) (lf 1302683) (lf 1302683)) (node (lf 9076653868811560468630) (lf 819740898920677404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 864791189248278582) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597305) (lf 7969930266636251168782) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1107994367903711264) (lf 1105927)) (node (lf 1035923583015338118) (lf 105558351306816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8523341871) (lf 86869874901022) (lf 8523341871) (lf 8523341871)) (node (lf 6510338127) (lf 747682759824424974) (lf 6510338127) (lf 6510338127))) (node (node (lf 95668115988614) (lf 3359067) (lf 8560262124484747264048) (lf 95668115988614)) (node (lf 26941189316623) (lf 6346391613663047041048) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 116556688949288) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1108015258624950299) (lf 16443547813) (lf 16443547813))) (node (node (lf 84023517546404981246148614) (lf 89620666974236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593222676) (lf 954846689524039704) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718215763) (lf 864786791201767470) (lf 7718215763) (lf 7718215763)) (node (lf 15906513073) (lf 9076734909961325903884) (lf 15906513073) (lf 15906513073))) (node (node (lf 8117414155484147122316) (lf 13087260712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825639465) (lf 85770363273244) (lf 3825639465) (lf 3825639465)) (node (lf 48934106603593) (lf 8265096208204882935862) (lf 48934106603593) (lf 48934106603593)) (node (lf 134156258083004) (lf 9076680871163843870740) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 891803995751956615) (lf 3408183) (lf 8560036937906308562980) (lf 891803995751956615)) (node (lf 7046766629) (lf 116553870278723) (lf 7046766629) (lf 7046766629)) (node (lf 869299194305118384) (lf 783720896249823272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321697) (lf 101163324604448) (lf 6510321697) (lf 6510321697))) (node (node (lf 5436088333) (lf 3309929) (lf 9076870042139403075640) (lf 5436088333)) (node (lf 131403519221903) (lf 963853888912687128) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 810742499382820908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 9076464693983683182604) (lf 16577781959) (lf 16577781959))) (node (node (lf 7895918115861830975622) (lf 918820090991370268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 7822131141761518780444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 8265096203806836424750) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 972855590743441422) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214846493) (lf 963864884029186092) (lf 2214846493) (lf 2214846493)) (node (lf 499763) (lf 783713199668396062) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 963875879145553984) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 6789194535126662774806) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1071947978161569824) (lf 1335429)) (node (lf 319523) (lf 864790088998453300) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 783713201413275678) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 1008918473160114252) (lf 1810635) (lf 1810635))) (node (node (lf 5167620109) (lf 3342661) (lf 8560262117887677497380) (lf 5167620109)) (node (lf 59926672416805) (lf 117660831105102) (lf 59926672416805) (lf 59926672416805)) (node (lf 954875284410613892) (lf 98960878764072) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925351) (lf 792724804284579878) (lf 1925351) (lf 1925351))) (node (node (lf 83417800140907063963435012) (lf 734172511369134104) (lf 9003056051943247773766) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 7084360455804573614104) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 94566456295468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639370194860736556) (lf 8560027917512914272268) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 119309428007061) (lf 864777994370547742) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107859607) (lf 8264916049926136627228) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1008905279020531764) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 9002803819577788989454) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 565253) (lf 3227941) (lf 1071957873766367264) (lf 565253)) (node (lf 1026915284114751620) (lf 1008906383028650038) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12684992669) (lf 864777994706092062) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 666609712476880908) (lf 15101305045) (lf 15101305045))) (node (node (lf 2080497675) (lf 3539279) (lf 8707691961886615994416) (lf 2080497675)) (node (lf 130304007577765) (lf 123153758814275) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528773) (lf 112155286896680) (lf 4899528773) (lf 4899528773)) (node (lf 7315693605) (lf 1044936279022436408) (lf 7315693605) (lf 7315693605))) (node (node (lf 7822230220957885309060) (lf 107212584845336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 7822230230848925761582) (lf 5436465229) (lf 5436465229)) (node (lf 13503516619794991923246) (lf 9076626823570268815372) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129505521685) (lf 98966985670696) (lf 51129505521685) (lf 51129505521685)) (node (lf 31339772813337) (lf 864776895194464284) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 864791192469504054) (lf 135804250415303) (lf 135804250415303)) (node (lf 729145) (lf 8781623034677966864398) (lf 729145) (lf 729145)))) (node (node (node (lf 581639) (lf 3408175) (lf 1107999865461932064) (lf 581639)) (node (lf 31338833174565) (lf 963875879145463872) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575583) (lf 8265060166213724373022) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 891797947900542990) (lf 8523604055) (lf 8523604055))) (node (node (lf 3288457229) (lf 3490139) (lf 9076870037741356564528) (lf 3288457229)) (node (lf 61027123585063) (lf 7526983234382605828120) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302214667) (lf 6715398563727063498796) (lf 5302214667) (lf 5302214667)) (node (lf 7047274535) (lf 6493893502061884063756) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615985504407) (lf 878296495806578716) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 7896161310237346398232) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 864786794422992942) (lf 14430134419) (lf 14430134419)) (node (lf 1071986469257216176) (lf 675618011578810382) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 86441664234464075638292494) (lf 878300894926897196) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4362543129) (lf 8265060165114212745244) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348761) (lf 918839882200711232) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040449) (lf 792716001010778134) (lf 1040449) (lf 1040449)))) (node (node (node (lf 335877) (lf 3522871) (lf 8560081973902582349860) (lf 335877)) (node (lf 1400875) (lf 123151745351747) (lf 1400875) (lf 1400875)) (node (lf 106115624272048) (lf 918828887084204072) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025179345) (lf 108862053597216) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 663601) (lf 3285391) (lf 9076689904751377694788) (lf 663601)) (node (lf 8781505959783715651750) (lf 7084324427007554584600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 7822239236948668891180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047028777) (lf 747674506507845644) (lf 7047028777) (lf 7047028777))) (node (node (lf 7896026205551422750854) (lf 954848888547205148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772796967) (lf 774704900767809564) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 1008901982499110958) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 1107963581577822222) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342749209) (lf 94566456254508) (lf 35736342749209) (lf 35736342749209)) (node (lf 516147) (lf 86866653413406) (lf 516147) (lf 516147)) (node (lf 1008925627905638552) (lf 8265096213702441074752) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211529) (lf 9076770944255903072278) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 891809487940616224) (lf 1335431)) (node (lf 1400995) (lf 1008905283517022260) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 8264925058224903012382) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 963882478899740748) (lf 1826971) (lf 1826971))) (node (node (lf 112710479093899) (lf 3293511) (lf 7231916401692590342182) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 8456355907) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 918834384642424872) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1044926383417786406) (lf 1990891) (lf 1990891))) (node (node (lf 99516339626131) (lf 878288798956634136) (lf 8707908152260916215888) (lf 99516339626131)) (node (lf 1466419) (lf 8264952076524132401176) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 918828890439909420) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941733) (lf 7674593209172499939340) (lf 1941733) (lf 1941733))) (node (node (lf 118759605084310) (lf 918823944785068062) (lf 118759605084310) (lf 118759605084310)) (node (lf 135801968418983) (lf 7527055294175667142684) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 1008905279020580916) (lf 65426780905495) (lf 65426780905495)) (node (lf 974937) (lf 7305793436785970806798) (lf 974937) (lf 974937)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 936856480001851424) (lf 4630683653)) (node (lf 30239724216359) (lf 107214598553654) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592311) (lf 7896071241543333707806) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 738667312957390860) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863536651) (lf 3473749) (lf 7674728336952530599984) (lf 43433863536651)) (node (lf 130303739076749) (lf 6420169582758764707864) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028807) (lf 123151745351720) (lf 7047028807) (lf 7047028807)) (node (lf 15906709733) (lf 936856485035114564) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832447000599) (lf 963853888912908312) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286629) (lf 954846689523990552) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395977) (lf 7527091332868290822190) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960233) (lf 9076680866765797359628) (lf 16040960233) (lf 16040960233))) (node (node (lf 85837127663781805736280084) (lf 10939334696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543159) (lf 7896071240443822080028) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 1008906378532159542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007731) (lf 6789077440436839301140) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4764917767) (lf 3162419) (lf 1108013059601661984) (lf 4764917767)) (node (lf 57727649128487) (lf 1008911876090257472) (lf 57727649128487) (lf 57727649128487)) (node (lf 864796144030826654) (lf 1008893184392675358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8523603999) (lf 1071941932995690510) (lf 8523603999) (lf 8523603999))) (node (node (lf 663567) (lf 3408225) (lf 9076680890955053170744) (lf 663567)) (node (lf 91277957943850287122169870) (lf 711652312464211992) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 783720898397323308) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 7674485122781442850828) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985488019) (lf 819744752848519196) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447573) (lf 963853891597418520) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158341) (lf 1008901980485648430) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 9076473702282449567758) (lf 1990771) (lf 1990771))) (node (node (lf 105014031999119) (lf 94562832187427) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288719513) (lf 1008892084881047580) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 1008911876090298432) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 936831191234117654) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152083657146372) (lf 3473723) (lf 8560118002699601379364) (lf 9740205152083657146372)) (node (lf 11611234443) (lf 13087260744) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 94566456066088) (lf 614467) (lf 614467)) (node (lf 123709958095064) (lf 135247849324571) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1543675923) (lf 3375481) (lf 9076734940747651481668) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 7895981166252251250712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 864785691287486508) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 891789696731185164) (lf 16040960235) (lf 16040960235))) (node (node (lf 3825410071) (lf 1008892084880957468) (lf 3825410071) (lf 3825410071)) (node (lf 65424767508503) (lf 918820090991149084) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 8264961099116549947444) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896983) (lf 7674584203072756809742) (lf 7986896983) (lf 7986896983))) (node (node (lf 53330676293663) (lf 864786796906020910) (lf 53330676293663) (lf 53330676293663)) (node (lf 417819) (lf 6420241643651337650206) (lf 417819) (lf 417819)) (node (lf 761939) (lf 1008911878103760960) (lf 761939) (lf 761939)) (node (lf 3391755) (lf 792723697592205344) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1597579) (lf 3359007) (lf 1062946276330831904) (lf 1597579)) (node (lf 29140078338053) (lf 864791194952532022) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094009373) (lf 7896017198347805163550) (lf 4094009373) (lf 4094009373)) (node (lf 999920077649821850) (lf 123153758814286) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 112711552966797) (lf 3440973) (lf 8560118003799113007142) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 1008922875703066708) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217821732469624815622) (lf 100064014286888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 936845489918836784) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190661) (lf 783709901133471768) (lf 9076843038133824847960) (lf 99516071190661)) (node (lf 7717969971) (lf 7527091320773662916632) (lf 7717969971) (lf 7717969971)) (node (lf 61028197523471) (lf 954857687458938924) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906480301) (lf 7305703363693911605260) (lf 15906480301) (lf 15906480301))) (node (node (lf 253979) (lf 1008895937332641822) (lf 253979) (lf 253979)) (node (lf 9076653869361651925158) (lf 810733699665920028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 963869284760207412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958569) (lf 9076680867865308987406) (lf 958569) (lf 958569)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 936857579513495584) (lf 13221601413)) (node (lf 100617059360903) (lf 918839888039215168) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 86866653675550) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 698140415144149006) (lf 14832738461) (lf 14832738461))) (node (node (lf 783713206178758790) (lf 3424599) (lf 7674737344151785357360) (lf 783713206178758790)) (node (lf 8707709976289488486540) (lf 702645109988229144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028805) (lf 112158642372648) (lf 7047028805) (lf 7047028805)) (node (lf 16443613413) (lf 936857584546742342) (lf 16443613413) (lf 16443613413))) (node (node (lf 47830836371463) (lf 107212585287704) (lf 47830836371463) (lf 47830836371463)) (node (lf 93089501971846011145191444) (lf 918817892102406168) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 8264961095818015064110) (lf 15101206733) (lf 15101206733)) (node (lf 16040927409) (lf 7969930265536739541004) (lf 16040927409) (lf 16040927409))) (node (node (lf 846763051944411276) (lf 123151745310760) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953542185) (lf 85767142047772) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 918834387998048310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16376496348) (lf 1098959680723746836) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 13355835527) (lf 3473717) (lf 6494001601647080685604) (lf 13355835527)) (node (lf 3288670245) (lf 112155286896707) (lf 3288670245) (lf 3288670245)) (node (lf 4362477601) (lf 954849990877544478) (lf 4362477601) (lf 4362477601)) (node (lf 123160269340830) (lf 96760244731931) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 270349) (lf 3195235) (lf 9076734934150581715000) (lf 270349)) (node (lf 105015240155303) (lf 819738698689347608) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162629) (lf 7084360466799689891884) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 5534689831825006821388) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532423) (lf 878307490923020316) (lf 118208171532423) (lf 118208171532423)) (node (lf 103915996881045) (lf 7084261378811794538524) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 918829989951537198) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 828740400520101902) (lf 16443662547) (lf 16443662547))) (node (node (lf 999903581552459926) (lf 918841537910636588) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864792845495992472) (lf 954848891365916700) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973286937) (lf 7896125303430559924288) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 7674584207470803320854) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11476770955) (lf 3375425) (lf 7969876235535350530084) (lf 11476770955)) (node (lf 15771984011) (lf 963882476215304259) (lf 15771984011) (lf 15771984011)) (node (lf 1663171) (lf 95662343831592) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 792723704772952100) (lf 843877) (lf 843877))) (node (node (lf 14161191059) (lf 3416479) (lf 9076861041537218084932) (lf 14161191059)) (node (lf 3288719405) (lf 6715398552731947221016) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 7896071249239915102252) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 1062926485121400844) (lf 16040943787) (lf 16040943787))) (node (node (lf 5972893717) (lf 89620801191966) (lf 5972893717) (lf 5972893717)) (node (lf 93694038668630720082395158) (lf 6420241642551826022428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 864790089736650804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 7969741115451901263886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 4362346525) (lf 918829986596020270) (lf 4362346525) (lf 4362346525)) (node (lf 1564861) (lf 7527046288075924013086) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 112158642372680) (lf 778323) (lf 778323)) (node (lf 3522835) (lf 1062939679260966944) (lf 3522835) (lf 3522835)))))) (node (node (node (node (node (lf 1106053) (lf 3277079) (lf 936839987327189024) (lf 1106053)) (node (lf 53330676293657) (lf 107214061682734) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564843) (lf 6641611579735509680158) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 117656200593480) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 8781587017975575740452) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 116553870327875) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681079912863791333380) (lf 1008901980485435432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1044925283906158628) (lf 1990885) (lf 1990885))) (node (node (lf 46731190542357) (lf 3506559) (lf 9076734941847163109446) (lf 46731190542357)) (node (lf 4362477613) (lf 8264925054926368129048) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 954857684640268332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194860933196) (lf 6493992581253686394892) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 101715094462613) (lf 819744752982736926) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669491) (lf 774704903049543708) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834291348) (lf 918833285130944564) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928128694) (lf 7674638246268285353998) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 106501) (lf 3522847) (lf 936849882931986464) (lf 106501)) (node (lf 125906229502117) (lf 918834390481076278) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 7896026205547059920926) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 85221681618958) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046286980775231620) (lf 3408207) (lf 9076861025044543668262) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 1008923970718318659) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 963875879145439272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1107982273275625499) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822122132367603810436) (lf 864774695835664408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 864774696573861912) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 810743595270570030) (lf 1712209) (lf 1712209)) (node (lf 69826438324271) (lf 9002803818478277361676) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269907) (lf 107212987940894) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 7896026204447548293148) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 7822284278442500816950) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852466233) (lf 8560226076996030562318) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 122887) (lf 3506477) (lf 972891874627551264) (lf 122887)) (node (lf 1035927981061849222) (lf 107215269249088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341855) (lf 918821190637289502) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 792718756098211854) (lf 8523620447) (lf 8523620447))) (node (node (lf 783713206178758790) (lf 3391835) (lf 8781623053369664536624) (lf 783713206178758790)) (node (lf 61026184060967) (lf 6420178589958019465240) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 1008923970718318632) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 1108015261108060268) (lf 15369543845) (lf 15369543845))) (node (node (lf 84023517546408279848181766) (lf 85766403588124) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740197) (lf 963853888912998424) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 7822284274044454305838) (lf 5704933395) (lf 5704933395)) (node (lf 15638077617) (lf 8560262104693537964044) (lf 15638077617) (lf 15638077617))) (node (node (lf 1302559) (lf 783720904101576748) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 918820091125661724) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 954863185017077814) (lf 5973401685) (lf 5973401685)) (node (lf 8523800687) (lf 8560226080294565445652) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 204807) (lf 3424567) (lf 6789194542823244169252) (lf 204807)) (node (lf 3825606697) (lf 116561319460936) (lf 3825606697) (lf 3825606697)) (node (lf 869299194305118384) (lf 810742494416699432) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510288929) (lf 107756703186971) (lf 6510288929) (lf 6510288929))) (node (node (lf 5436219405) (lf 3195245) (lf 7674737355146901635140) (lf 5436219405)) (node (lf 96218744414351) (lf 1008889885857480728) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 819749695013699628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 675616912067182604) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026205551489900690) (lf 918841536836894748) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424759956) (lf 7895918118056491204636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974708232082422267924) (lf 954858786970566702) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662549) (lf 1044913185855111182) (lf 16443662549) (lf 16443662549))) (node (node (lf 35736342749213) (lf 1008900885470511148) (lf 35736342749213) (lf 35736342749213)) (node (lf 499755) (lf 864777994169024542) (lf 499755) (lf 499755)) (node (lf 123709622493337) (lf 1008911876090347584) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 9076590800270807924758) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1107976775717404704) (lf 1597573)) (node (lf 417827) (lf 98960878886964) (lf 417827) (lf 417827)) (node (lf 855787295240175770) (lf 7527055295275178770462) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810587) (lf 112158642389068) (lf 1810587) (lf 1810587))) (node (node (lf 5167751181) (lf 3162439) (lf 9076770951952484466724) (lf 5167751181)) (node (lf 59926672416781) (lf 123156241842254) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026932878448541828) (lf 1008905279020367912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 828753601303609382) (lf 1990887) (lf 1990887))) (node (node (lf 83418980840614172431630340) (lf 702645109250031640) (lf 9076843028238220197958) (lf 83418980840614172431630340)) (node (lf 12953460911) (lf 810731500642664472) (lf 12953460911) (lf 12953460911)) (node (lf 8707854107422429315212) (lf 918828887218683948) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194458083372) (lf 9076536751577721241612) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 101165338640532) (lf 878307491057238046) (lf 101165338640532) (lf 101165338640532)) (node (lf 135802102669479) (lf 774704906270769180) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 98964502806580) (lf 65426915254295) (lf 65426915254295)) (node (lf 974965) (lf 9076590795872761413646) (lf 974965) (lf 974965)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 1098979471933243424) (lf 2483134469)) (node (lf 1026919682161262724) (lf 1008906378532118582) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1548461) (lf 7527136360068471586846) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 666609718919331852) (lf 15101305037) (lf 15101305037))) (node (node (lf 3154370575) (lf 3375445) (lf 8781478938181588418608) (lf 3154370575)) (node (lf 103915728511117) (lf 5829873772398985314328) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 5235081256) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1107986671322202139) (lf 7852564549) (lf 7852564549))) (node (node (lf 1237015) (lf 918817891968114712) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 864774699795087384) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412361) (lf 8264952088618760306734) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943791) (lf 7305793435686459179020) (lf 16040943791) (lf 16040943791))) (node (node (lf 51129505521677) (lf 100066497314856) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825655861) (lf 7527136358968959959068) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 918834384642572342) (lf 119311441649815) (lf 119311441649815)) (node (lf 7047159865) (lf 9076770939857856561166) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 1044953867785797664) (lf 2617368583)) (node (lf 2751782949) (lf 963877535526600768) (lf 2751782949) (lf 2751782949)) (node (lf 12819292335) (lf 918821193858514974) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 936833944174329870) (lf 6376054815) (lf 6376054815))) (node (node (lf 5435940877) (lf 3539291) (lf 7305793459875714990136) (lf 5435940877)) (node (lf 61026049777679) (lf 711652309242986520) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 7084333445201925619756) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 6789041407241773760524) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171548823) (lf 783715955829489692) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573477) (lf 8265096191712208519192) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 918829986596061230) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130857723101360) (lf 6493929531958414721038) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 86441664369572614550798358) (lf 819749701120606252) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3825541145) (lf 918820094346887196) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 105558351347776) (lf 5973401673) (lf 5973401673)) (node (lf 8523620417) (lf 828744798566613014) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 335897) (lf 3359035) (lf 8781442902787499622436) (lf 335897)) (node (lf 3154485291) (lf 123158389325896) (lf 3154485291) (lf 3154485291)) (node (lf 106115490054320) (lf 94563234840616) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709890961617) (lf 108859906113568) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5436219425) (lf 3482023) (lf 7969930296323065118788) (lf 5436219425)) (node (lf 8781442908838841073806) (lf 774702703623634968) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 7896026213243641315372) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282128667113555558440) (lf 792710503452639244) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1253401) (lf 963856087936163868) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 783712100156768284) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237829) (lf 7084369478396991160372) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443416757) (lf 6125057700878335901710) (lf 16443416757) (lf 16443416757))) (node (node (lf 53328528793625) (lf 107213927465004) (lf 53328528793625) (lf 53328528793625)) (node (lf 516139) (lf 963857187447570462) (lf 516139) (lf 516139)) (node (lf 119311374647448) (lf 954868682575216704) (lf 119311374647448) (lf 119311374647448)) (node (lf 3293449) (lf 9076861016248450646038) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 936845484885409824) (lf 1597575)) (node (lf 1466531) (lf 1008905279020490804) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 783713205037154334) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 1008918475173527628) (lf 1728715) (lf 1728715))) (node (node (lf 95118293049477) (lf 3342663) (lf 7969786164642314584102) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 13087260750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 47834058006599) (lf 100060793061416) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 828759098861748272) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657349) (lf 89620398538776) (lf 9003056057440805912656) (lf 86321931657349)) (node (lf 3691421747) (lf 810731504266543128) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 963864884029276204) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 9076545758776975998988) (lf 15906676909) (lf 15906676909))) (node (node (lf 118759605084308) (lf 918821190502998046) (lf 118759605084308) (lf 118759605084308)) (node (lf 135802505322663) (lf 7822203199355556839452) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 98964502855732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974905) (lf 7674728318260832927758) (lf 974905) (lf 974905)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 972885277557686304) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 105557948629027) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592303) (lf 8265006123018195828766) (lf 4362592303) (lf 4362592303)) (node (lf 1810645) (lf 792718755963994124) (lf 1810645) (lf 1810645))) (node (node (lf 43433863667727) (lf 3539285) (lf 7969876242132420296752) (lf 43433863667727)) (node (lf 6936768500368374268044) (lf 7084252369413516525592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 8456306728) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 972885277557686299) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650327059) (lf 1008889885857701912) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638464533) (lf 963853888912949272) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 819750794927980590) (lf 5436448841) (lf 5436448841)) (node (lf 16040960209) (lf 7674737324360576057356) (lf 16040960209) (lf 16040960209))) (node (node (lf 85837127663781805736280076) (lf 4832387112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 31339772715033) (lf 8265006121918684200988) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191327264458147414166) (lf 100064014434358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007723) (lf 792714901499150356) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 1108015258624950304) (lf 4765048839)) (node (lf 3825541159) (lf 1008913531800387648) (lf 3825541159) (lf 3825541159)) (node (lf 1581121) (lf 86869874950174) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 85222217744406) (lf 15101321431) (lf 15101321431))) (node (node (lf 3288604687) (lf 3473761) (lf 7674737348549831868472) (lf 3288604687)) (node (lf 91277957943850287122137102) (lf 774702701744554008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 7895990184446622285868) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 7969633027961332547596) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171532435) (lf 819740898585133084) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 1008889887871205400) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 95665967923246) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 738668406630514702) (lf 7852679219) (lf 7852679219))) (node (node (lf 122606218043535) (lf 94562832375852) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288703129) (lf 85770363322396) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973385289) (lf 105561572573248) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 972859988789952534) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138699) (lf 3506491) (lf 9002839860469435924516) (lf 1138699)) (node (lf 15772000427) (lf 112155421147203) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 810743593928343592) (lf 680003) (lf 680003)) (node (lf 123709958095056) (lf 135250333057056) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 8560262135479863541828) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 8264916047727113371672) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 7527136367765052981292) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 936825693675978764) (lf 15906726091) (lf 15906726091))) (node (node (lf 5972893719) (lf 89620667678748) (lf 5972893719) (lf 5972893719)) (node (lf 30239992635415) (lf 85767141785628) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 819754096684089396) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 8560027918612425900046) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214830105) (lf 864786790463569966) (lf 2214830105) (lf 2214830105)) (node (lf 1007667) (lf 6715389548831227346974) (lf 1007667) (lf 1007667)) (node (lf 761931) (lf 112155421147208) (lf 761931) (lf 761931)) (node (lf 3457291) (lf 828752495148040224) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1335443) (lf 3408159) (lf 1071953475719790624) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 864791188510081078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559221) (lf 8264952079822667284510) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 8265105231896812109908) (lf 1810525) (lf 1810525))) (node (node (lf 774704907278172292) (lf 3457357) (lf 7674737338654227218470) (lf 774704907278172292)) (node (lf 97318390292645) (lf 1008922871206674499) (lf 97318390292645) (lf 97318390292645)) (node (lf 126458200121538) (lf 105557948629032) (lf 126458200121538) (lf 126458200121538)) (node (lf 8929278100447367282850) (lf 972874284790382640) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136316053) (lf 783715955561054232) (lf 9076861052532334362712) (lf 117110136316053)) (node (lf 92487031301390908245950482) (lf 8264961083723387158552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 963864886713696300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 7674638245168773726220) (lf 15906676909) (lf 15906676909))) (node (node (lf 221203) (lf 1008893184392585246) (lf 221203) (lf 221203)) (node (lf 9076653869361651925142) (lf 8264952078723155656732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 1008905281033994292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958553) (lf 7674737325460087685134) (lf 958553) (lf 958553)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 972886377069330464) (lf 11074183301)) (node (lf 127005875364007) (lf 918839882200670272) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 954849988058873886) (lf 4228309023) (lf 4228309023)) (node (lf 1810589) (lf 78073580224526) (lf 1810589) (lf 1810589))) (node (node (lf 86871016292486) (lf 3473751) (lf 7969885249331675054128) (lf 86871016292486)) (node (lf 8707709974640019669132) (lf 7895909108658213191704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973352521) (lf 123151745400872) (lf 5973352521) (lf 5973352521)) (node (lf 15906676933) (lf 1071965573368102982) (lf 15906676933) (lf 15906676933))) (node (node (lf 47832447049751) (lf 734173611149213724) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 7896125281440327368728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15034097868) (lf 819750798149206062) (lf 15034097868) (lf 15034097868)) (node (lf 16040730801) (lf 8560226075896518934540) (lf 16040730801) (lf 16040730801))) (node (node (lf 990878240020267148) (lf 123158389325864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542169) (lf 954848888547246108) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 954863182198456374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16376496316) (lf 1107966880112705556) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 11208417415) (lf 3506485) (lf 6789149506826970382372) (lf 11208417415)) (node (lf 57727649128485) (lf 112163272884296) (lf 57727649128485) (lf 57727649128485)) (node (lf 96716463925156082222497824) (lf 8265105202209998159902) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843297) (lf 96767425511456) (lf 1843297) (lf 1843297))) (node (node (lf 401421) (lf 3309923) (lf 9076770962947600744504) (lf 401421)) (node (lf 97318524477583) (lf 864774695634141208) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 810742495758942252) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 666609712812425228) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782210711) (lf 85766739353628) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702859460773) (lf 711654507863588892) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 963865983540903982) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 882783596853854222) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552459918) (lf 94568939372588) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717040857240) (lf 963856090620674076) (lf 101717040857240) (lf 101717040857240)) (node (lf 103971162662587912732344344) (lf 8265060184905422045248) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3350935) (lf 9076536757075279380502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3408193) (lf 7674737337554715590692) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 1008918473160097859) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 918829986595848232) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 828752501791981604) (lf 876645) (lf 876645))) (node (node (lf 12013723795) (lf 3383707) (lf 7969930297422576746566) (lf 12013723795)) (node (lf 3288719401) (lf 7084333434206809341976) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323533) (lf 8265006130714777223212) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 1071933684510359564) (lf 15772246187) (lf 15772246187))) (node (node (lf 3825475609) (lf 774708756708950046) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 6715389547731715719196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 7822284277342989189172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805995245751) (lf 9076545759876487626766) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6509830173) (lf 963865983540813870) (lf 6509830173) (lf 6509830173)) (node (lf 1548467) (lf 774706002561171486) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 123151745400904) (lf 778315) (lf 778315)) (node (lf 3195157) (lf 1107975676205760544) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p30701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128e02e84a2a48b18b4921c6570ce546460319190a483053c32d85b8a47f046c31c858082d716b424f416782d6004c0b3523da47a3fec1309028a47b09941358ff6a477084401d8228a4730f3c1e58b0ca46f03e4092514f803202548a7484591de2112424c883109148d641a888f046e02cc904523384de0b52918c6c7046115b62b6861ca45f01ec04f41df88060ff432c81dea45b0e2c1c3840e9e83023c7a0424988a2114c124522b889e0e6a914c0f902c9489e2268468a423023c5e6509f8d961b3484f421f841600bc149821e9f0f03e409540e581ca484476a80e31f0d489603d80c0a44701ec05e521d80f6028a3c5c75b0ee11e1e3c3868f0f154026226846a89db112c276467ba012487233cc67b0c1219e2484c90910f30fec4418878a443240c433c8f710cd487e23c86c3092618e42bd9126a43b487456081e515a548760f581f716d1486e90c921b041207cc564521ba4322b4c0f88b2ca43307ac1028203186d485e15c82c104ea02820e1c1a3038540168028209040a07fc55b52158cb219ca909d213040607c40fe8aaea427484c55b81e51591484e0f581f716b9484606b80cb1e3d483e03d80a0a41b06a40d180a081df01ec05f40e581b203940778ecca417005434f52098daa481e239849aa40b11cc02b849ca4070c842075201a28a1faa8ffc1010b4a153a415c82b23fb23ec3f651fb8dde08dc8fcd14511c147de44788f90fd522ce47b88b2a3eb11c424351f391f2223a8f8d1f123e6402c1258ffaa3e7097c12a8ff2a3e33fd480d8251200147be105821ea3db037407580e91e3d3ed60bc817302fe3ed28f5d151164547a623886a7096e121a073c75d0c39036e19b86a900660882066c0db01ce03347b140db9d96036c77b51e78ede1f028f2c0f9024d02a6263862309c9029605280090151478e29c81f301e1452e228914aa3bf067421f8131039d1dae0ce8443016e07422fbc76b0ece1a7a0eec1a503b913b6139830b05e1139e27385f709d947762cd91998fc22082804c20503fe07cc5575005a00a2b040fe8b2ca00b07dc1018bb688df18ec3e1412d8f821f0c3ad86bd0d3d04a6094800b025911b623783fd08d93f2e020848c901b0064009865b017d1f663f687af800a1f643eb46fb8df61352278c07f09e2028a253c061094d1e6e47b880c894f11ec2d986e5094d054e35c848a80d70124025804d008e011406e80df00d63d847e99015200a0b7c10991d52082054c37390450f3640941c6824082a74754820821323b6092481283990f364112062c6a9043d01ae06f80dd0092012c023804508f601ac72b8f4d1f963f3416f86e9018a129c8cc865b08a20772035c0df01ba01a4033806b0096011c02291df20121ba48f091db02a647748ea87af1ecd054e37491db23c20b7c0a987af9eca1ebc7ae51db8426476a8f0c47b2369477e8d3900082a7084c37482df1ece054c8e851dda3321ba423d80c502be129a8edc38d048d054e0a98246a3b315d42f651d78b5a12928eac2130dba09128e9c329081d474623d86db0949473e020812aa39b00640b251cb81f205a20a9c15315c1402602291b9239640228dcc47b2371472e02291b7201611ec8e684a70dca472a8e6c045236e402c2d991cb8f32403a8e4c4790422010c01151c78a9218721afc34f06be103a475c8f911d5471672a861ca38746f447151c18d8e010c24751bf91a2222a8dec8fb105546ee3ad8788a37316bc25051b78db646c28dac5af094920ce07d840e8fbf00fc1b0812a85bb1f7c41940878352021a16cc2dd05b2103a8d9c47b094146c623d84a2a35f1b848d6c6e905d9469e23d91a6a357460472351a188020bc240ed1a1103946a629091438fc6208a455d1431155469e37484a2a34b084c12451a381f2058a40cc6331031468647f88d2838318e40e0519f88f6129a8cec47b23371ba4253518d834646328ccc2130dd209228c5c42508d523ce0d1918a914b23fc452480191da2002474c48711132224383486191e623a23f3c7e710c1465e318919588561f0a8c9c8fb110d46463748246911323a44798888917323fc45c518f902623523f1c7e31155210647e88408fc31f8445e517f834645fa8c6c63d2317108c0e15189911623444185187884245ba897c63d225d461642d88f71029460e0a78194a2ff18fc8bf5181834a06a405f517f8862070a8bec27305d945ee10d8ff6a2f31b7c3c2517783ca30f28bac1e5188945ce1d2840b05e945c610a8217081d45be13982bca2db10bc39087c4a2d706441a48194a2d31f8c3fd80f0a2cf21fc409c8fd102545961ee9010a2c70d0443f885991fa21628b0c47d08fe18728afc317068145762e385430ac9456e2a1859aa2b30c848abc273084e103a8aacb5f1596306c8a9c4290232449a3f4c7e91172166a8a8c20303fa2ae28a7c1c3037e10a4095514d862e0e028a5c1a5029a07728a4c6c30921451e414914591f220d246dc0af1eb5030e06180110189214e3f388528fab1f5446d8680a28723bc482514185aa44fe482884f91de213a425c8ff109544f607c8022a27706940ef513990fa44de47f881ca26b241c412c8d9104944ce20f8464a263109c15c512f8346027440cc42d03851f963f28818a25b066c04581b7225703c4894c81311fa1fe20e0c1a302360702893c1a30381) (ReplayFast.packedGroup 6 0x20ec17192b285cb0e1c1c582a085c71b6c74282e308c6118491282db081e0e1c97242e380f6475c961907b08e21b6c106922505860b8c17282db210e1b44379928d04760dac1ed83e10f1223a42d9916a8ec3000c96d906104a641a412b907300da01bc0348ff901a23dd43b0908b259641fc84592891fba3a140c5877507c20f7c2318461244a0b6c207834b257d1dd683f86d508e608341b59225058608ec41b883d11f621ec46e88970e8612743ba9084a5131b54239820d06f6165492c889511262344476883b100e08ec0a382c3038e488a3b0c07b20fe094c834825720e64b1c842876121024a2439e9291061e0302948d2c7210a421c379825720e60e4436c807b08e6094c83492a307b64a4417182db25ca23a674282a111d2103a948d223029e1e1a944c6d90daa11cc1068fdd2522163424e889111f6237494687848ec31b64129906904ae41cc94483910b62062c3c491bb07c205a41ef876108c603e41b45289a58e421436c825320d2095c8398e851fba4a44944846308c2489416d92e6a5134b1c84286d900f61b54239825320d2095c8398e8525460f6c0c68fc101ea4a2417182e505b6421c379830d11d24b9e20792e58ec21e12474c429014a027c26b803d11d241ea944d223038e4a2492d529180f63a141b5838707160a849488463081e0b6c06052918db21b54239820d25214b7e07a8144a547095c83983e106d60f8c19086d508e6094c834820d1d0a1b64963838b210a0a84948c313058608ec41b883d11f621ec46e8897251a4a8c24e527da3ae495495d52719e1603747fc400380064a428e6c6db23c11b4e16f91d480070134001908b25b6418493e8fdd24e2000c845804d25b6418493e8fdd041a1b4c74292d720d23fe406880dd1eea3c2c03d92e100ea05bc0bf817920e63f0401c926d01f2473496f8894a39b11cc24e91cd0b120754060816905b64b8e1c2840ea5c308343f792df91a220ec11b92dd858603028e6c473093a16248e680bea4fb11cc1bd9259253a49f444a52dba5b2475495cc2df25673dd40688ff88007000c3a192d8a54f1414247400380064a468db907e8733140c27a861c8007000c830804b210a1b541cc908125ae41a49488ff901a203740c08f751e1601d4000926f25433f742c6925b038e07c40f992230cf20c3c6544399800641840259085252e4b5c834929100ea05bc7fc817f02f205cc8398fc11fba4ae495943958abe4222001c6d91d0a084c001907f23ae4204122824725860e3c1ca839920f641cc7ee8471005a060c02480750fda23ec44392a725ae41a421582d8a3af11ec36c91d68007084c84286d908e60134122824706d60e3c1cc90731fba05d4001807500024a5c840858d028a201c4768893213e127483486cf01a6421c1748f748007013423986d90fda1fc43f588fb10f623e446e88971006427c83480d301be3dd478582e9210e1bcc367849d0b1203bc3c181c70eaa05040018680a13f427c95090870d9e481a96cd06925af03a47fc42a385b60a8c040827ea5ab11e42b8877102a610ac23752d38d5e4222968d2af21014b3e3af840e872f0e541cb840ea59b184c33b52cb8f2a4202964c8fb11ba1a02963c6d90e8641a4133825320e641841c792c58426091a961c6db25831ae437852a5a54a41ca939d27321014afe3c79088a57b15ec1ad8770a57742243c7908aa5730e449308fdca51b1d54340873d25191dd6845873d210e1bcc3ba8680a56f0e3c12352b588e200b424451cb830e472a94fc479253d4ace2d891caa56311c401684890b7a156c953908906b63f02957c79521154ab6409881ea55709ec20751fda3fa221a954c02d0b794a9e01684890b7a154484486b70f154a963d69080a54716243c152a1a13e0b7c843851d1ee94a7e0208490a53b083436a8238a5371b748ed52998aa215cc244907aa52f009401680291f8241ec2b984790d72124294ac17f1ff14a4636c86d5041a11cc3f687f10fde23ec43d88d10e7a237444b883b210e4a4437987550d014a4e1628236a52311cc10686d5047212741b585890f114a3e44a927d046d4a363799086a51711cc369858b0939427e17091d4906b3fe441a80d1096a3dd402e907e906b3fe402280d11eea016c02e805920c2427c83f825b106a23e4925c8e10ddd20d6239820d1fba20d4447924b24be12741b5908b251316243c35235841a48d2157c007002e1b0c2b8849085430abc150840ea50f464c44852858f3a4222941c00700264a062ba835b025549fe3c9908aa4fb234441d527b8c26141a93cc00700221a8c93c5277856249da93cd0850d4e0ac483d92778a0a028a2d5c6950e6516962d585a50c3949d68f988e0a4e706047fc52719ff249be0148fc101f200b483d847924ba009474280e901a241a47ba807b0046085c10a926d081e07541719222a4db0abc935c1bb245d49a616382368b7b11c43578559091116ee2dd86110b79499e03191a6a4cb178c931c5490b71491e9238144a29311e48a4526182e63fe292fc37b24a5497601580271e15496e239849d0286491e9238892a4b31b4c2ca849ca4af01d41d1c8d10fdd0e861d084050745495635b86f081b7082c06d5253841a492a928c00b000e058a927c00702c949361068257046e480403a524b8d9a014c11c524988f6127a923c8ed100d)) (q (ReplayFast.packedGroup 6 0x201c0a2836b048e090437182df210e3dd428e8a8901591246109879e8723000c00084bd096a130c83d907f210211e41c88045009601248308fdd0dd246d21c8c003000212f483d84790986420425a907f072215cc02084910d061b0c844849f0b5a1ffa1c8c003000212f483d84c3210212d483f83910b5e11e484f43919f82000c00084c3210212d483f8fdd01ea05c425085890b5a422c1c88145100e23b441c925324ce4182250c0030002130c84084bd20f6128415790890d4a20d2250c003000212d483f84bd20f611e4250416b8dca05aa3c8c8d50f1323f44584577a2ce117a000c001239a42022b6c47323210406073861d0202153a253c5770ad90e461b5837b0b0e4182000c00307223c2c0004391800248d4742800107223f7425387888b53157c252c47109110e462d4908b246a129400187912112498403a839100521a3c341834b1f8116a625280010dca49841c844a5800211ec00187ef11a220ec3fa9061041a1b3492f823724a6422c1b586e50b52421c1678f7500ba12923fac0010ec311ec031919a8723000423d92d720d2000c03a925d248e129211cc20d047100060018391000216c493f4001800649fc7ee907f009a48d400186cb08e60e442c4849d112a234441d87f520c2083411b926100010a8e37c82a280030b0c00186cb08e6013424e888f11f21fac03a800124ba496c92681c7015e1d823fac213071e1b9c842824687231e243fa923507221e1a934c20d23ae0b3c94747f5a0fe48d493490611fba49847ee926f246a01340018075005a00a43fa907aa4df000c3f788d11076494c1b587868b53000c36f85a8a4d30e3c3c3524da5ae41a40019247a4f220d291ac0030f5641ca8e6c7a90005239e10988e6a37700a40be8074a323163424e516b841a49a284fc06109413a160258e8504264182841c5971ff3181c45ec8bd11ee2322785c5ad24fd3a16025804920c23f74473c38d2321230e03f861c90df1a9c36486ee8fff1e4484547f59f824a143ad86c325791e7e37392b68f17148c03c88a711fa1fd23c4d08b0f26000a33ec779167516a68dd9284872b47f403a438b80c2473211dc6350b01000e001823b000646dc841438791f6239a001d07f00060e1c2599080870f000c96c8387095a41ea1c3d0830e861ae4378868f0db24b5495d43498032031a172c5710bdd0b6e35c8573253d043647f886f07f5000e001810d04770174959410da106000c8b5810c828308341299292821b3f7493090851fba050483f90610daa427c2398045047642042c6849d111e23e44618ff9021a0e547e0410d8052043211dd08500ca3f7483f90610daa0834239804505b6422c2ca925906f6225444988d111da20ec403823b246a051a16dcff901d241a406e8f0b252e42140328fdd028241fc83086d5213e11cc022800700263a141c385890b521274448889511f62344443883b021a3f04936867d02560d2417283e108c2103c0ee82db01850b96106836b05ca0f4411d82c306250436239849d112623b4403889111f61ffc07a925b028a07941b5810d065a0f7a1c3c6d90282427c0038e850f1649b41c3801500220f7c1f087890692118434a82a1081e0b6c13f4387802a00441c5838705ca103c16d827f0d2a1e0a3c5ce85249a0b94917921d0c7a449c231842907c5177e3ad8782828345ac0b7907f210a418436a909f08e601140038fdd00ca0504840858d093a223c47c88c31ff206441cad2af2102199c2ef879f0aa2422435b835b0f1505067ee816f08e64a5c0c68ff91f8203d40a0807504a603748348f0b072a422c2ca925906f6491a1cac18d1f8203d47fc816f0daa1b64937924d0b12178c2f2925b0de207cc1ca8e02a49b1b64926526f9d0a0b94917921d0c7a200e2189126828306347e08fdd02de1b5423987f10fde1fac43d88d111f2225c41d880324b2127484585890db205041b5924d8f121a1c378414181ea1b54106823b028248d61619201838e030a1cac6b90d6e0e5483d509fa0fe4a948398045213e017c02c90611eea4a5c94a86d5249a0b1416790690e7a421a84fd29720e601147ee909f23d74214830509f82ea427a33ec67d253102b60568004a3af1b3c28e9206a2d70164959509f84ae01d49008b20a10b016c9594b2186e24a722c3c2132321160e2c1860b0b0d23a632c867691bb11e4248488b8c7206fa3b0d2231ee91c2e47c88028007420c8db800280db11e401e92a6800701b4939816f00061a8494a90731ff203740b981791e163f747e080f90cfa00e494f812b20f60d6c969467d8ae615d4969907a86970d6c2ba877080db000c03692d720d24b6c8308ff901a203747ba8f0b0696420433e92ae8697095c839907f009a3a1433e908b25123f740c5870b0dae421c3b083e107be118420f87c716421e3c11a908916120d2c3bac2db081d1d86912844f070a0b6c207846307c610a48f5470b8d421bc233ec6a10b671b64378406da0fe0134001867d25b201b4000925d252e42047fc80d124de4a847ba42e38dba1bc2036c04d000619f403a806d0fe2418443d91d5112e427a036c04d00ea1fac47c92351eea4b8403d92708007000c93840698de61c2a001c76100064b4436d927c8007000c3b092c320f64b6c830825320d2095c839806d00d24b1c8eb908521024ac444588d111be) (ReplayFast.packedGroup 6 0xb7c06043838b524492171c2e307063d2a948c353048e1a0c117822d068e0a7c16c840f071209021a9c2a906a608a2946c6e904890e0e76380e1223603247d8928d2242096c135826904ca429c87190cb2122016c16f8241048a0e0c1c48683045e08b41a9928f853e103a946d28d0e8e432a946cec704a6097485390912513016c92942e385c6424412790a704ba432c132928322414a160b99056a5071b4c940cfb124ff034482b42e3a502438c17190a704b6094c93f528184ce09ac93fd0cb22420aac92f42e39d8e0acc865826922421aec17142b385660aac116923b0d061a141a3824705b20044121827f0712103a159c353056549f625786ee815b02b49035279805e0a2c8f75275806a0cdc110405380a60dc411c5273916621da938c6c5045d49be36e9254a4d31a0c1165261884e45ba92fc6bb045949768de88e30ddd496e2ad84a485670acc11452598d6647bc8c484a4a4a71b7435d924da58a091411788350459491e363822ea48b1b1c1165235855608b2918d1bd075e0882904c79d22492006400882ea4030e9c1d08371193147fe3d590e2a3f71e9489251f9905208823ffc037094a08842a887fe8a231b3412d82368a17142c3068510a25b45148f58fcb003244b23f7c6d500ae0b1c28987eea3d71b5402b914525ba08da8f0c71d0e99476e17486e32349233617488cca3af1b2c47188e1232647cc8f4852d240d15b602a856ca39b0f5423246f9881e0a9e15386f9237109ee13d869e8e5b0b2439651c18af6124a8dcc07d04fd46d63c38f0ea33713748f45191906a0f828b9c6310f7945b61c28168a2b3112c234514f8c5a15fa896c36b02d1427e35784a4a11704d424e5089a0d6163c83850878d72123a842c45303b142062119126a0ff11340ec507b9a6604fc6a950739abe04fc69b4b218db2177a485d287093923fe32c81da91fb15ec8a448f99d06187247bc44f22e523c647686a7006a238c477d1930949013e02782c50d9a08da476c6a70ddd1fbe3f78f0a91bf1afc24748d98cb244ea468c62f0ced1fbe44b87ef046d233e17088cd8dc60912465c1e5178504068b0810091931074896479f8d9a1e7a463c6cf24d1221e23c888691430634940414180960502441c0571641031610580c4815314ac05441b5833606d20e5c19d039507460ce81d08447082c1114221841608820dbc19b036d06e60cd81b88363066c0d841b3833606ca0e9c19d03a5073e0ce81ce839b06740e6449d88e6127211bc20d046d1f263d987c8893311cc24c40f7910603da436c88310d9209e44188269037220c40d480f9106203a438c8d910e121ee46c88a08fbb21ec3ee47f190f61fc2002c8d10009225646888948fb723bc3ed489f91de227a3fdc8ef0ff5216e47b885a90ab23f442a47f391fa1fca44dc8fd113521ce47f887280f323fc03c486391fe218a462c8ed12150c7e47c831e8eb323c43ac468191be1a02303c8cf0c0d21de464860690eb232c3034873918a181a438c8cd0c0d2156463860687f721dc1fd47fd90e60fea3fbc87507f51fce43883fa863f215418f40f78ffa03da03cc7f300f11f6e3fb8078800b1f6c00247dd8fba0012445c1a3111541a6370924880a301448eb5061831a4a0a7eec5e124893f2e02b929c894711ec2514249842609227e0c2112461087e356821e9eeb11fc8ff4f0b80ae482237dc47d0df51dae329876a81b7098c06d4e8588f23f2a544c0612371054e23c815291f7017c8ed48bd80c2478240cc1a3103109fe10a827e848b084c12242438426090a26ac47d09a906f60d181bc837f068c0df41c583460712118c211046108be108822e84570844115422d842208b2120c2130481123623c848c892711e4249432b842e0caa2a7c47f0a9d08a6108822883b706940ed41e1834a07820ecc1a503b1123e23c848e891711e424548b180be4a6a151c21505451b4e02d86d2912711e48e0488f8c7645b2443c4fd091d20f6011869104890b060a4802285770aec20082c0900f181c1fd880711991e7e12a879e90731b848d8406d8d7e01b241ac44f22b1201e46c88768fff0cb409547f591aa19aa3f7c87b10791346268850c8faf0e0c207479f841a0b1c8fd44a1a3f21bba24dc8e50ddd122604180c0872300d42398837107a23ec43d8887112e0e42243c03508e6238c47088fb11f2221c4478391890e122424e849b0aba155c32584c70c0e22f42cd414780120302056d2750ddd000e001839104d641cc056804d1d0a41fa056c0030722096c83080ad25ae41a410980630dd24ae412240ad80060e4412d9061042609ac83992d720d21284930879f00060e4483f86cb08e612d40568589093a224c476880704b6418496b90692566162410982df04820dac90081468f3f000c1c8825b23d512867ee838d00be1282056c0ad25ae41a4001839104b6418402f821304d641cc1c684a1a572090224fc213071e1b9c12140ad80060e4412d9061210a3f74001839104b6418413590730922422c0568799210102b693080ac848f084c123824507060b62056c003072209ac83980ad1f82063483f84b504b64184248908b0b2a2cda0a2c63d229d02b6001839104b64184842817101ea00a4001907f096a1b2c239839104b64184109826b20e64b5c8348491211649642ca88911126496c47d88ed0fae))) (q (q (ReplayFast.packedGroup 6 0x3eac82781c91fd53f2626a861c9e9716042be804111bd3b1e22483d122653b1601f822891df1f8c29047df8d7608aa3edc63311e51e2e31981c28e5b01848d944cd88920f542344379811e02bc17e81d123c61fec4114289809612cc36a807523ee127209cc20b08e61fb43f591bd228a47cc8f78fcb240e1274144828306f20ddc09c87f70f5e13343ed46a180b244f22dec6d5046d16a602d91da869315d43ef42e380b20d240b6406b80d601d2138c6cd0096144411c8317087a0b5442787f6808b01749124027808a4a042c99111008a009c8fd9120804f011494088cd214e1b542d4911b004e424435482710056011494088cd214e012c171873f0dde432c47188e1237a45148f782fd0a2109c694080450b26444425a82712241164e02e883884e301142588ec6804f011401382711072444425a84b11d8e4482138c027008a09c441c91108abf0e542de4271808a09c489086d725310e0e2af909e84e3011494088cd214e012c171827123fe0e0c7e4803f0e5a0d5c892822f0d4a1b1c87e802d00ea1fb43d19193223e12940c6876515b50e0e8ff8271008a4a0446690a70daa012c171802900ea1fb43f59145046e0b0c1c1835924110e0e01491930706009c9408147045d0d7e004808106be08ba138c271252e3f22138c72d2411009e94080591fde4a14940805900ba444494f9121096a49a402288cd214e009c88d827125020174888929f224212d40038045119a429c02582e3045e1a8436386c521fa44940168c8d00ea1fb43b288ee84e312d436a804b05c60d5c1ac8fc9224a00a435280750746239493e4027808a4a0446690a700ba444436a804b05c601647f7929f224212d47a5883b046e3f2c2938473041a02ac3918ec5195e009c03a87ed0fd647cc24e859302721ebc82b84cd04e203743c54f4b85c60e8c03a8027805a009c87e92cb1e9549a60229281119a429c171929ca3f71cec39e911b01da432a466c05b119946761968220a247043441f829a8a0700f4281848ea1c700a425d925a9f6300ec1164ec9a50e3c2a0a1c6c702853b1e39d911a905720ac11048fd807e4aca3ffc6b30ffd23ae32d913a9003001c117475f881e0cae3af832a8eeb001c11643838d421b1c362838321f91cb601f86c506c208ba385c8bb0b2d1bf601e848c89371aa493c427f853e1bf413f4487805a01d21c9c6950d0a1dc2159c359045d050e02188dc808b0114400410f89de13e4079c5a70b421872022d29f22420b8c02284c1096a130c25e911b2222447c87e803d09fa221c449848d0d421a0c36190910aa215cc45e912500563f247f7833b02e203d406dc10f044101162439111028601240258fef214e239c24391110286012c85386e9008e3ec40248fef008a4a7c89080f321221aa447e91230d920b8c76390e30b0e0914377844f07260b9c471840f237a031406d82811f9200e4935414382864a7c89080f321221aa447e91230d920b8c03a81818746126a0a1c4872222415c0c08173223e2a247f740f391fa121c88882e300761dd47e480f31f62011c0a18075237605c488f80d31fde432c45e82ab24d1050e0798fb122464a7c89086c905c61fac1d182b311d6239486588ed0dde43f433f86a10e5a221c28b911a81e71dd47e4803b042223f4243911108f64a7c89082e300f6017401180f301de071c94b919d00ea1fac8a2870b1d9216240ab81431fdd4676024804b1fde429c0ab919c8eeb121c888927f0eea3ec2764c05d0182467c16186e923f51dd601d847b0422017403d802301f63b1c07780c108a6415c07490cb24da1dd2159c04700764a7c89091230fd6451415990a7059e144247ec02b005a424487e86c7110e4a0a243c04d22464a7c89086c905c63b1476488fd004a00f401c90fd1f921a9c37788f111ca156c1d1848702e201d28fdc511214d23f647e928085674a7c8908ec7055608b415986c523f6438a47ed05701d6446c9689123009a4a7c89086c920ae4b4c903851b0a321274075911b01120b8c7628ec911fa3f240bc80750fda464c8de92bb21fa13f4907921d050210b40629127212218e4363849291fb448c94f91210d92013482b92d3093a481c28d851901d602241718ec51d924b5447e90fd2576464c47188eca5771a9c95d52d5a246013494f91210d92415c96992070a36146424e80eb224a4b543d1911ea5ab4a7c89091250d4a446c0448ec51d924b544719193257643f427e92d78ae63a1296ad29f2242449435291230d920b8c37752d381d6446c0269123253e448436482e3112e22543f888e525a201d40bf817302f206048718fef1f92447c07c88a1224a1a9437752d1805600b484890fd25971b1c44340ad8d92144c056529fa53e432c0749056a58f1ae444352bf8086494a95ec04111f9221e01e8886a57712948fa86270a864ae627492b7913e21d28b5c6d122d54ace35d92b186ae08ba957c063236d4a5619c9294a54f01848db52a58d6647d2951c6db09454a56358822090034a547a5410f9002043a950c6d1046d4a7e3a39282a53b08cc8718fef07420dc4649529b8c621f0a941d11b0b5303ac82b42e385c616a489092951e9600ec848824f04ba429c94190caa5331aec378529782f2415a94ac0dd20ad4a4e36d86f08b53001c004825b04d2099485390cb212200ec7a580c91f62) (ReplayFast.packedGroup 6 0x35561dc877921c2099483c48cb8e8a4c721bfd32306fe0bdc4658423038207cc65a8e03061e35548c6826f0c7e449c08181191b1a106410d876526264c0c14a528787aa11b289ac6e704850dfe9918425239a0674236885d08d60e9c1eb8433264e4c5489a9311250e106418b87b304de1de43fe88670f964a641bf532788da0f5c212885d239a18fc8bf9127263a02240818703264e1f2c6ab8d8f1b6e4c9465b53279b1a35546da8cb5264b0be494e532383e6342a8c6c089011e46346fd5321884a133298fc423099945de8bb8bbca63b10943e1460b8cae195422382d510a2213c412890503a61f2409787730cea182c2dc531b883e0f5c234531980b6090298bcb73038232c298acb9d03d23632989c41904360f141a253119aaa07a45c95307823206f297ac6c1045944d65e281e91c11349e16a88530a452cce20f846896030b4c5808d2696371f2489a81d2960319f41699307084618cc893931115de21745998b3b1602194c05b84470e5609bc58d8905109e0bf416a4b1b96662174580872b0f921de458d87c10f86112497a874508d54c460f582d2a61b02dc96c530783e607ac59c52f9a5f20b5297ec05f04814a7620c83170756086c19e93030539354e360822a9a4f07ac0f28ab88fef08d421f819d0ffa1fdc433884f253933466938d0d19a2342411a877d1fc5349e97e82351726355c6938d530fb6086c3be923b1fbd4bf67f18fe105f2355c3be8d52a5f3209442852f1883e1332848c62d21210cfe1f9833ea2ab108c23442d38cfa2fec169841d16be106431f915523ff01bc5f450a78456310636286c10f890b4e169930d185a308e21289018e3211ba169d30d0cfa2fec61d90a71202213497e8c43185a109431887c10ec61f0c61d9307188a4c5c1698c3f21223104326877710ba30348ff92f90f912176225830f08d50b4e9888c2308821de4169846b0896303497c92f10f910b4e9888c2308820bdc42e84690896303413792f905a608d45f452f98e5630f242ec2f725f20f5c98a8be91836217410d884505394be62a8874525f14c4622484cd08d611a456582f7074e0f445f48c1b0212086c14e930306894bf63e58c44a5df174c2b250a7a61a30b421290a70e061f0c318863f25de310a853c841102619f45fd9317261a30b421292fd26221f04318863f0c6e310c5af8c3f03f6429c56583d718354c4633e8bfb261a30b42128841262e4bf442c8763262a2b2c98886310c7e310c0fd8b5ea62319f45fd9317261a30b421293132622310a98bc089012245fc5af53118ec62164420930d185a19f45fd92fd074e4c5456581fb16be449c081835b2622306a989c76310b221044098425260e4c4c5af80910c5606e497e9315159604140838c1b23ce30fa98ac3a7099a0f5c6118c1b17d20c5c10d833ea5fb11b423482f708964bf414d5313884a4c1c3b18789113645fc893808902064c4c61f8627262a15942e085c70cea195c62053158c4e180c2a184e91882149c97d5313a24e040c42c811b02462b2c60d83c726234bdc1a082f7062e11ac2248c22a61f10c43e1530d8f9a3112985c71509e2478a984c43103814c1e38187c2a60b0a6c1a0930390b6210a97bc84110b24bda980c1030ac54bfe26384e8a5fb09bc60652fb8cae19da97cc6770cf2195c2f752f785360fcc1a052f58cee19e432b92f38aea17ba941c23d245549e600286808cfb4a0c33e842f24f2082462147138e2e1c4c34f52f18ca230f2941c67d188a4a0c3e58c42a39b11248e652838cfa4a0c61652ef83fe2d7a975c3d708d94b46188846c8cfb19f40f892dd25d64b42976c5430c9e3734313819d0cf2149c6e78dd70162131c22388730c0e21d445788270fc615940e9858d0a414bae2169278a5d310bc93c52e78c261432972c6bf11b922de3f388b6a5c3131c27152dd83e6375296dc23306fd4b6621f864f027e1dec0e9838125ab219c41052d38dc6090a968c1e517594ade02d82f0a567195c33a529f903622da94ec37d03920b4233ec67d084249e40f98e08919707cc4654b31a2fe18fc598512188420c2c89048698a9216da33ed28310d219f294cc23519694a5e2638590a50f36d40f48ba4a50b08d41bf4869884207940f98bc3062207047018447099a11ac2368db508960e9c1eb8d551b1a32d405782ff062e1d943bc823506fe21944348859109e0b441f383410c7e040c8935283884249e2940c7791b6549fe32b85e50ce949f6210926c96630ac43e1467d884207ac1888b3b088e19540f28ab9225e2cc42358b330896112405884c70a5a2c0458d872b0a461f8c482867d0f9149e6318926d8e361f0a935c7790701450e8a18522a4d3112423552258cb2452a904c317046a1fdc42782d292131ecc3be8317121147fe2228447181947ee36f8782915b1b949244591816e194c3d9872b0a46229c45687e310aa209c48281d30b221f228fbc70309d1478e07387709fe3194c09f84972352074a455c8ab0a3d3ece39580b71fe20b8c7d951db820a06d289ec40b057122ae45587c88247048c893513390f6241a892c871120d242648487c8a243112c235511f8b9e442a88dc6332101444618b810ca123195c84850fda56e138a865d05709c9429e20c86270122427e08581b8a123178433a485390a622b282bc89f102d3fbe362822a9fd7)) (q (ReplayFast.packedGroup 6 0x1246720849f1cfa4d2c45886b50e6a1d042488e891d161f1c9498e8b00063a2472c861b0c2a183c30c85bf11f216542898e1a893f098412e8e970e6a1e3c248c40d0812127c95b84908f1f3aa4937878f1d4939069978e8d049e39f2715d3311c821d0c74793590e8a394c97a803b1c55394e7208e530e8639fa729c7431d2939063a28e530e863902729c4030c1e1b0415693270f81390673d93591c82394c06c8eac9ca7000c1328ec09c83394c1328e409d1f4ddc7474ead9cb609947394e7f9d5a099473f4e9584d64dd273dce7b1d2a093c7434e7b84b6099473d4e8f9d5a096c747537784d6095c74a537584c23a1a9b9c6c1056a08b29b8c1a3034a4dc44c781fd12854dc60f281f112b94dbe27f920ca6db25cc0f2899ca0e70b3c28e907318214bd615692f4a3fb47f48dd42b38d8a0aca06dc6b10676036a9a2c6c32689451e8a391eea6d700f427e920ca6d3103420181a303520284052803b05714d9e2b88770a6cb069c0d4821300c6008a9acc2df26b14d8e1c68240a6c31794924535fa6be30c40f18b26a6bf07e40f38acea6bb19540e8535b8d46096c37753598352069402d80c6a6af32a43e68ccaa51b018c9464e3990fe117a715ce2b0192035471c4e2b9c560384727535582ee16341445353a6a603a406e8e36a6a7397c06f8e30a6a302346365333881a1024999534fa30247129a6c1c91cd14cce1769332a69709741338e7e86c300fc1b05349897a12d49a451ad897a130475a4e51881a10240d481a5018e46b425148bd808e012472888bd1c794d2641c8eb2a68f13ec9a2c5710915032e8c080cb01a6037c715449b84be126a9a1c04d0939032e71b8e5f2302032a9a0c6a70d523a640218e7ca67f1afc27d848e830701341308182a67b095c0c1c18300e94cee4d4808b1289032e0658e4680d701ac10f5339970602346815337a30238ea748d1811ca501ae41883a300d50ba67268e9105d2031a99ac1a7034a05bc0bd81711cfe39641c68162a5bf16241b5804902e24b7a999c1a9034a031a998c4030c1e1f0a997c25d04a639ea4edc08d13b54cb612f925da4ba0312995c9dd011a2532994c1330399479e31b842b23cd42261049088a64f0d641155323812206da82bc52b0c4602440db9057261d4c5e10a821305d54c5631291daa62745fc01c88029ae3055c0ae802286c30d846b8531188f211f4283530f8c464bfa983c7150e221a7a981c7690eda1a7a976c4510cb6057c0ee52dd8c86191c6f952d98d1e1a0c3b852b3a2fe18fc21891270072124c90f87150f894a6631281ff21c94a5e228814d03b1482632d814f03b546363bb84970b2e45de29087e3117d45d632d814f03b94506228815b03b10a7638c850e81331b0c95e88dd0132071214cc29d07ce0a625c9c5e31725439620e808b036d42260ff81f316b92e960ff895886ff43c4256910083932e940e442d3851a0d120e4c1c905a60dfc0f58b22a0f7150c2e4856486ff0724169837f03e24b72401c63f10053ece20a82fb10a13dfe31f8e0388621f026d9c63f261d35c6362823085e718fc8a942ef85e6101c177488b8236222a6aac429260d2146137829a8cfb1c64283437f83920b4c33e837f174a2142668c54310e521465808633086245fc40181c1022e21443058dd31bae1ddc6e780b11b9e1f0c3e086bd0ee21d6c38c8dcd243a14b47d44851960235e421881c11ba21d943198803020645fc6eb87b310a2334432b866d25da374a668d17f0c66200c08b84f10c66068c30e8803022210c40e086750f821794073854e995f18cc33b4ba583e20b4a5c9c11b0afd2c06319915294e31f345e24a25886245fc428c4ff08dd19ce39582d48c17195c2f2867286ff07940f88bac8393109416981e5160229c41eb81c90cfa0b4c1bf8b8316e6217423684cd26362e4c17b8ba5086609bc11a8a25015e0b4432a8851104a074c09f8bc10bca182c395917690c7218c42b4a71839219f41698b01033a21742668a250f66111c53891770e5607945c18b73173a2e9413782fd08324822538c1e5172528968ba8bc491971cac8a087c8839319f41698b0106fe18cc8938a2503920634465867883932c0433e82d306fe18cc8938a25031a06ac0ce885d08d619d433c84330cae149c29e81c9262e31f46568cb7196632bc3139296839319f41698b0106fe18cc8938119144a0f5442e818d0cf2045c3ed853d01460044120921d0cea195c3c38187035633440e48a711ae133466db8e07027e3342538c67d05a62c041bf8633224e046451283d510ba063433c81170fb614f405180110482487433a86570f0e061c11481ab0f861cdc0e48ce71b6634cc6d8821b060a1ddc8448fb283931de466881c920f608d47bf4a2588da0bdc31991270232045c114811102061f6c044830f099a030c872853d012a19e433b85e50312184c3c38a2514e235543a487031c0535563a182db0a0d29c6969906900c928965388a2500461a2c34989b51aaa2882512c6890d2226e45128d558de23552538ca7514e2008a872c4cd0c66449c08c81170452044408187db0112028c00890e503124acc0b650e5899a0c3c17b81950bca1e1c3e187030e721d0c701ce031a1a363c65b929d1b6d380e7018c8d18fa32cc6498317075e02bc96c4e039aaa35c46d98d331b620f143bb872b21c9) (ReplayFast.packedGroup 6 0x102c15f4e9d85363a6e2748e9990f6211a74bc427061a089c74ac27305713a4e39787310d3d0d7e0d4835e9d2310fc7f8437988860de23dbc4ab0f6d146e257851a9d1f1b349ad4e8d883a415a745c04b2679060e259818280d700bc0354e898c424bba056c4af01590516004814481331b0c04c433b8d620cea5c9c54917253a1e295930e9d0707ec98a4e818c9e4ca214ec63b05392cc62178b308f6b106c8ed4759806e496201ac03524b503fe07f916c833f00f493b40f7833e03da18fc20f063d06863da875880f3068403c4e51883a394273fc037254916f602b85bc9cfb1b149934e7b89764aa21c1c0350705048e31c8122809f0954027416b88f605aa736c44d11b11ffe21181c086a31b043ff40fb86a203ea374c6c30dd1396e02192449cb3109494d4e5580863f02729c44d22e90cfe19f82949ca318ac9914e4f8c5615dc9914e4d8cb2179c33a4e49912601b415b4e4783864c4c051411f8856047c3b783669c8b18bc29e86708c7b1054183845e8133122c31e80989c8318a487248c78c56231a71ed1dd039d38ee3278133039d38ae26386270c0d38a60a684510735389e213913d06c931f629380f0956f2eb40468dcc92171c8423748c7811a06da45ec43505f609bc22f83fb06da0b423ffc03b056a08c2280c4f30a0218723dbc02d0d4e1b2c3db80750fda1fac8c991f3094a171c9a147b78d9600b435385d90ba2242c2524249849207721fbc7b50f6e1f521fac3f707ea21d21f4c3eb07d221d23f7c64b0a8645dc2cc40fb81f60caa288c04b0a211e3e8c991bd0ffd1ba602091c08c3700dc35984a48c333dc41278f7a808f069c0d4804686770cec11045bf8d7e4d1a28dc0570159128625082368a33015c46342e9806e1acc8f742018e3a0282000d33126a6000428d4199802e482a000c199000e0004998874105d23a720ccc0070002103420481990dba146410082f10489127624e817b24ae20c2100c0070196069407741f5840207d4557455b83d22ada28cc0010e6a4cc20ccc1992662000439a80072666034c722419983324cc400084910a321d0439a8233000e4ccc0698e4d1c9e1fbc72a4519800e032c01e87410a3212b425c8ebc8a333acc2588eb4893b1acc93a4199800e46dc000d33126a60004036878f033212d425e91ad1d66186400393491ca21ba20ccc00126a64cc4036878f1d7212e4760936f000e0662023c2110076008a000c001008e3a820ccc0d31d21011e0748e7280034d4c2489331034606a40cc8047004a00b40158000808f06649a9849d0b7e14649a98047033212742df847b0ab64d9401e88bc8ab74d4c0cc849d0b7e4cc40d381a9117a472430d80031d863a7474986a90ab522f68c08e990dd3034c724461b8d7e221a2dfd3311ca6001c906449d8332011c9a99331093a001c02e936f1c4d12760cc849d0a3314642df91810c3516fe39b93308a334cc439b8e9c893b127435380470922103420482ed0a323a347518e510b7e31f230cd36f266114668c080d31c8a14642adc04b0f3d1276023847b26a6018c9b280390ab6034c24e93368ab7018c8c08e4701a2397a24ece2908f64d9401d86e900c61a9c24880d30a32186436488e311ca23c48de83a30ab6127403a9181117938a603188389c4f3a7430dc0d31c9d186643785198c3618543078619269d127699a8109044106660cc800701da0ba606a91aa833306649a982e92662068c0d480ed013e38a48c48e2a85d348349a94199a6a64cc4016802b00da127c7404047a6a64cc40d285190332011c012802d00560ba4282934c85d3068c0d480a7056a01b474040019ca6029c15a8001267e3a02023c4912662068c0d4804701da02849b7809f05d20a0415a888d1c4e0002174c4d711f2394a023d3310922001c01c82e91c82135c023919311f203b472942e9807600e400384910502011c8de80c501d2396a023c047034e06943f6889100ea034c074816f1cda1b2c24e85892302059471d81711c79011e0d481a5009a012c02382e89c83068c052419983323a6a715c4d709fe141474e91e91d3138a6248933105020ad40628e7c8333013499881a3035239042489331034606a40cc80a126de027c26b85051d3a0a0415a8e9923d239f44468e2785ba03120ccc6cb1c5202242488199034600f401d93411d3239f471380a505020314414883123e646fc903849d23ea131c325852d2575389e01e8e990d96124499884ff1d3a475c4764519a6a64cc47138e9b1d46013428d80250a31146e0d181a901421c7404f45198d9638a40448491266206640d1803d00764d0474c8e7d015a3a7427f80a505020314414883123e646fc903849d0a36146495d4e27a662186c30a860f0c32034c0768e591c4e47147618e2b26dd389e36584912662068c7138e53241a0294012803d00760a0474086a924b9389e365804d011212440cc81a5005a21bc35388e311c2464c8f991f5240e127426b851b0a32483495d800701de389a72cc4912662068c75f8ebd09fe4dbc9b580a5004a00ec75982811d0621bc8e180c49ca713fc2828eb49c830094016802b1d3239f428282b5014d38ae003918091f31a9c8fa41418daa05023c7cea1097a3a622dfc2cf1c8d12469988e2b092216fc3c78ea104ca39f23c7c26904ba3a1a248c4910b7f4d4c24fc03b26e5)))) (q (q (q (ReplayFast.packedGroup 6 0x944801470f8812109c485831f8f9a0c7c5f04325a706047c133d277268d047e9c182771952352c08f8c371ea211447a98daa823f4e0c13b82f3176e101408f8ded0c5209546a58ca90866109c0578df50582207c4118813109e099c4858dde84cf10cc20282f7084e02349bc83e71de2040c13342b59a9632a495b8daa84cf0aac1b14255a7061c3c12a82b5106a44f4731826724b632a215ac25527064d1c937901106124cc45734255856a1c3c9c1827714ae294c398938304ee295c38782b504aa223c38d920b24c24da41924255a706095215ac70f2706113c15a901b24de40441849356a0374e0c9a3425584aa32a215ac70f089e10149c1842704ee0bcc6548dab176e095444783651bbe02341dc8ef1056a1efa12acdf51b561da41dc8779202240c43c286d90dce40a412a90028e630c84398815182a24a0a387d3831ee21c3c80d901104ee496a1a7c40b069e0ae2387d3831ee2404438791ada4b632a41e78b2c8e1f4e0c7b89011235a114413b8d4b186e02bc97743e7918e0f9c38751ada35a09dc93751ad9ee232a46a58dab26b246b27b8cf7119520bfc6a54ec1884e3b0415c860f06b21f129c1c31127050d1e213890b1b661efc1ac9216854b109c1a382a4a707462c96884070e3647e621391f90f7d4e061dd8c9aa6ff109c207829f06c54df61dc83cf163d057632d815d03c14a3e190928f1c514dee213876d0e3e1efa95bc23507724ada9bcc08d03654dbe408913726dd021e3098093010d4dde3958f6a9ea332a41198d4b08a236ac12191352632090436e805f1ea24dd60598de6a6e7150c71e536f9d86379a9b5c7771b914d96190839a854b0a94207420184020ada9adc1dd00b244ea9a7d0011eb60b3c80f5141888a44fa1afc35f0179406e9a7842708ca352c65482ff20224d64190901b073e1b9c122805b22823d6c0578c36a037404402f901b04894d66121901b8dba09ac80d534f884e11946a5842708ca32a417f901104ae40029a6cd4b1b5610f411993411be94a3e190928f073e07649a5c6e700b60912947c1a50642109c0ad91d5251e48f27a8cf51256e0dd47b6534984c2095c7f9533da53e41ea7a9c23526793d467a8826b1ea54d1e654806f16594d066f3913f8e56194416b913f0f91098e1318ff2876f2cb41db8daa9c4f016c02f8f4c8e6320d419181a900024d4c011870301364da2113c2271c4d1cbe11f82ec864b3a5c397873106494cf61dc9002a66f3c840648f889d2f1c5c74b515b8b92456a16bc72b05ad4cd60988380a66719548ef42d781660b5a998c071196949de92d9276a6532114411525998060b0466c4ea5882a3a928fcc35905711c3e12b82d08e1b15dc0d8467f8e1e19fc38642778f9a09da759c71d05753a961b1840f043209b414a4ea39d861806058916884ef0bcc13b4377a26e02bc1bb860103a1181695688c68a8b4584096431f882e385c7598577118d09de99883d304ee3a8c5f08d210856240404580a51de20f2c6654277a6620c841b5832d1ee209dc215811f12022f846b68d211c46385c0cd8417265210dc045826f0c52393c4088817102a0f2c3d687a1108a22cc14a829b04321ab41b181030aca15ac30285450a8e00dc086831f23f109de7b893310642109c38d87bf0ed21db413b925917c23a94665841710260f2c71c4ea3861a20d47518e5e84ef06940a68e2908a2103c1cf86e704ee066412253319b9610d4998842b12022f846908e17076a105c1838e4ea66310d42138be11d4a0ed420b881310fe3a8c22f532f88be18f420b8b8ca653105c75088c71c82344a752cbe10e3611bc20b8ea498fb02ac63e5327990e02bc5f853238316077298ac4391d854c3e30492e6a27b397c41a4377833a44dc425837702190b0632a913c8297052c16052ff96d202bc5cc5169a2d2208a97cc531092e1482977c0c31eb5455e22181d08647069c1919156a46b02ec91a52bb810614321dbc3b725513ae605784431d714ade7ae931920054aa611a9002a54b3ecc94dc845102d49de06191391eb9483e112920ea0af488c003921c824344ec03d9056822b04540908022a4170c3474b920aa4eb02946dd8bcd076a022c778526f879a0ed458f525d95ee0f34778525b87960f345735259886e10e460a52579ae20772926c1350309491611a83b1212548d605c8022a41b0d941b3803f0459482e139842722fa0bc493082b9042601ec02d9369044a49348ab86910d3f0c8c0114325884e455c8b883250d3d481e3b5844325f10dde1688377039547a6184830718e547767ac8f5704a23d9a13dd17104f6103a8edc439086a30a28ebc301060e33628e2c03b24bd460621b9180a387070c8938039243947066a58ca905fe3d6c6548d4b1b564c648d6c23505fe40028d5c0b11ec546267ab82651ecd03360668eef202e033c7ad5181886a34f28bbc0e11ddd45b6192840ea27b02bc0e847999ece3db43cc8f649d432f6c4638e1086d33a841b44ec1884e3b0289cd1391ac202c460a5139815e02cc62a505783ba44ec02c80c09fe344e422f4fc1807a124a7b8c3090602321a761c0b10ca60742760c2b9068e103a75fc52d25fd3af604780f09d73193c0e84eb588a2103a759c437086a35b441a8dca9d5b00ec91a41238852048a754c13f0c9e073a752c8c71c2d3a8e1848cca9d43) (ReplayFast.packedGroup 6 0xc4c12a4fb18c6a471a7a8c00701810956017820f04aa0a8475080a5215e3bba750c42b1201099e750826722713a8610783d7085600bc12a91e705423d4489f901b227a022c4808ea10e061efc1ad8edf1f62041c0378cc2a15f42bc5c6808d1a2544fe48080a4a27b2b040378b78a2730f841074267805e09dc18982669c3f176470f50af811648427d8c37716ae2c7c5738779046a44fc5a44f5397c22d5c0838e229d7b208475ac79b03091b163628fb106c51b161b186c506cd19fe29685371bfd083e017867f041e10a46d987031d6a37d46b68d2104ee10dc5ab83cd0c7a21fc4208fb3011e240470b4eb58f9a3ad21cec45107393ad633f8d4b005e33fc137820f0eea10a44808ddf1bce358622280b30e56194429684c71a4d268644d878909ca180c2b0499d86423ad23bad1d71ac2352a373c52d1d7919fe1078429244e3d4c7bf87690c7e454c0178901203611a417e8db3089219fc4ce8c6315a626846268c290ef24c1c04783bb1de2415c3ba90b11f0245e437347758e862fc424f923c8dcf42bc85882cf0dce424a33fc4490cfe36cc3818f7f015e1dd42368743100645fc1b0905723124e047ae4775815e09bc17e8b5716820b04047881f1046210442787750531406e57b806f18e53d4e107863f22a63d46583806f190d3a9608188029197193c2e493728ee7194446542d5920e1f22107c20f08561efc38a802f05aa2e343e0863b179a023c0528b9905fa2f845bc920d06422ea411a87730ef20ee47964773888a1dcc89f8bd49cbf18ec7524d6186020bf467f42d59ac2397c215820f23ce1efc3e087030c763a8416a4ea58e321f1272fc42b041e479c3df89010e06358472f8ea1883a022c17e826f1d42398e94d829a9cbf3584107842b0f82187c3df8703120200bc69084451cbe207c91392589cbf00bc689808d11363afc68c4d61841e10ac3e0861f0f7e1c0c48091e7005e33646ad808b1d42205c44f8ebf1ac1387602c8162917b09bc14a47278cb607821a3c44d2635083e1a3820f0ce72edc3e68be085ab00bc0528cff1a2609dc046925c841f1dbc2158347005e0cb4339872701160bf445e8e1d1ea210dc72f8321041e4cbc7318ef11eba0b5443f922f08a2210401c8ea4841f3d44045841d03363d4c720820f079a2d5a7a9c3cd169d3d46045841d03362cb46fa8ded041e0ad270ec6730166379c3e68e1c9cbf10749378e4f120249d245ec08b083a1dbc0cd832d04ee37d46f68e4126ea083a393c02f19fe1f3469046739a960c763e68d6c85ab3bc47ae9223000e48ba107c4450f6609bc17e8811102e204c3f2884b021a211443f82d505a2083c14d82950e521c9c025824f0d5a00ac1108829228a08e418e88bd14aa1f521f3c445016619ca1a3c3e7068d2cce26e8e7e8eeb2d5c57384451ea11db632d815f03c10f9e2268b3286ef10f42228dca86bf14b4464434787ce0d1c3b6876f083e00bc33f826f05fa240405283771cbe2f845b492ff179a2de4160808f1046213c1688257049e3b3c784877506bd397e480867f04de0bf420e808b1d42204440b91371096211414a8e5f17e244e47a8c24f05a1397e05782c105a2093c6654377814a11241bb8ba9179a023c77883b916f10dde22480a50cfe09bc17e819b083a022c7788e5f1d42204442582d106ee318c61487b306da04321bbd13706ee0b046e54ea1883a39047504e5f815e30a41dc9326868f0f9c3b78d65173239044089137182a35b422383469c7b1dec2a185c7027e166a1f3c02f171a107c48080a5005e107c4808d1319b2300c2218d210582207c4098823109e02340178cd91806110c057825518e60f9c77847d98fb201d2418c37710211c8694d82948e1f4d2c1cf467f8886111463143b79022111489b82c086cb09bc4228294868f44e49ae425584aa0bf417f8c7284ab321c1828cd881e314b405980f084471dec2a1811f8c9e38f2017c02f0446047c38d8254823f109c401835b023d0a7e596829f176d0956111830d04a90c7e21f936e84ab109c4858254856b18a47a84255a70600bc1118255268e0bdc1d384270f86183c18f4255a70609dc01783d3044632a46a58dab046a10f417b8df50ef24d02111c22304aa00bc9c182b50e0600048c842b5844609cc12a802f27063b0422783e0844700bc11182a190060d6c7bf4223805e4e0c12a8f7104461c849a38e5f074e0c7a111c4270f7e4e0c7b8802f04aa4074140832d06b60d647db8ff5057600cc3568223106246fc1a3876f007a404c87185f120310a7e0838dec84ab1c6c9c18277005e0f4c12a82679a964dd48e0425584e647e208fc63f22fe0ac43e2402f84aa0c3412a9383084e0a04196871b023e0ad413381a5076e0c8420782a126fe0a7c1b291ad205600bc77843b7a706095415a832504ce0bdc9a381a50e36109c4858db3063d0c96937937d195100be7fb802f0d5a088c41688610cfe135c27086e92045099e9c18267056b047c9c1825505ee09dc6548d4b056a45d49478df11b561dec1dc8235269a400a15ad38304ee0bcc5db82551a9632a408f871b084e30dc05782b50642242c3e183251bbe183c04682a11de10c9648587c31bbe183c046840f05420a7c1308eea823f0954598938304aa047c19283b724b60bdc3874f51820e06d21dbc4511952352c7a883b68e63)) (q (ReplayFast.packedGroup 6 0x397a5e4c6250c4618845e4436980860da25d3c779174d4f462e585d318b10d3e213834ea78b10741818e4ea607172c2e98e20a3db10ac98187c4a2ef47b49e29176a0d741ac1279096a79f18ec283506384ba094c83153cd811a2d629e5c3070602271a9e4c0d320e90d8e1b18ff68ab743fc25a9112840f3fdc149902a83eb07d42ad81f5159207ec5ae41f5840e07d22adc1ef0ab54f1e35f848a9f831afc7e0509da13a03540648ef686af176c1ab50a1903a073a84ecf6301c23b2a83acf5b01aa405a5a6c08f01162d821abc5cb0ba62d320c8c19106ae065256ecadd076a2b7a832d065213a099483a509d84d6419283ac25b20bd41968328261049e4272832d07504ae4192846d08d04ca096c831508da11a093c8504369884e00f40208368a78b03b406f8ef6a2ef45dc80b53c38b96174c6f553c18d1e153a9b2c05900b64d92806c30717c5333e0468b8098d30bf46a44c6598ca31a263dc42903461a7e8b8869f081d0b2616482c5201931a663d82ff05fa31a263dcccf060a31ea851c2c9058a428a863c2cf218d4efe9df830106122f929dfcc0b05fe2f9a9decbe7060a2fe2942c43d25094eee2e58af498cb0c1c180830918c94ee63218596a76f193c09f81d2a76b1a6c344877090c7218c1a053b3874e11a29d8c6870f094ebe3b2831ea75317440998ebd1c7538760f88c1e837b48ec76281bc972718e45c9449d805a127208bd3a91c39025e04b81170379294e4b981fd14a54eb677780c91eb51b06938822f0d821efa7a8c0091ea14eae0048007017d4ea600c801301793dde1358f769f273dcc1328f92a74f2e7c0fe8d82a70b3c4412d8f228e6310fc39852218ca202cc9c2513988821df489c922125094e9631b87c2a13f106c84f538d900604449c69296a747086c654509f8c52427a9d0c19b033a2da29cfd1eb10514e769ce81fd03e22da29cecbb703ca30da9cdcc1503ca2e6292bc65b24ad35561eb81191aaa4c6c20286c4a73344bc6c8534d96624e1a954c44122710b0622282c0a4c704149a64e5587564aa26a9c65b24c5143e7f78d5324763954762850ea72f3fbc6a987bea72b02248bf53939de248ec7fb539188260d029c7c413082a338a9c6d31324694cd6999882110ce1de499a538b887e111c6e5538984de10643f953878846402299ac317075a4cd29c2c72b0a4516ae34785aaa707002400c812aa703200c989812a866721043f98333052d18163028ec2a27b006c00a913ca6ff10bc2075129a25203c27dec10b1f7942be04490ae863f106c18f9188a6fb006c00a80bca6eb006400980c087030eb41c05111887a4442926c5d124994dce20d819b10ae217c08687e50bf21ed23fec1050836066c52b833d0bf21ff28c2d1850f69295e20d810514ae1ed29b7c71b05b21efa947d36f251e360a9b7c3c1075e36aa9b5d1750f0d4d763bc936aa6b30eb419e490b885e242a89cc64d22714d5e04082bca69b04245ed4523898e14b4291431f82160c7a9a5c129020e3ee29a3c7190f794d0621a843b1b950a7623c847d241a0a72998c10b1dbd3a060588e80a65f04140d853278eb61e1298bc6370f814bfe8c281b0a5ab1f346cf52ab82161d941a0439f87fe0e7a947c3b51ae949de1e0845e8edb11443b6435f81660d7a93ac75b25b21e123fec85b0ff949be21284689d6b3ad440a4e29886a18f21fdc3f3065e0a52141c28307f51c3e94b814d0e1e38a292ec23d05d5496e35d822e9eef09847bb52478d6e16ca8c4c41b0c52042c0da4ea9887e3aa2857c26d057940a6021924694af205442d833c8e6304fc327838125aa073a18fd18506810b6615e82b904ef00ec938420f80360034050402f84ee0a84017842b04ee083c18f917f05e60b648c491ad24e90d8e398902885b3113c7a9429f807600e41b1427784ee083c8df831f064210ac0178901014a42bc7188a5723123bbc16c8eed23ce10ac14f93571dbe0d6c1ab87bf1dd61d0c8e0c2511df5295e017820f04ee10ac48091bf235a470213bc20f237e09dc017831f07a64a3c5298a57089e0c842158901014a470471887ab25561e843cb8efb1e024bfc7814f5388560a84234431f841e46fc18f82f3064a45fc215802f054249bc8c49010863f497418f832524b610ac0178901215e49da14fc29f0f9a3d4a18fd25d24b6083c18f8453005e45d413b8df10f0e36ac947877b1e054bfe36c9302a5df4adc9b58dcaa56f1de43bd8e24a4ef0f84778431f9d420c7c92e832524ee45fc01783e123814a6e9568e50a51f33fc0458bb6a4ef497418f842b005e4624192925b07c249d6808926fa62636cc4808745243a409c06a8f5c9df33bec3d48ef8a4bb083c8dfc44b061e462a18fc2f3237e09dc61b8bb7005e33fc6d58ea11bbe0c7c728525b805e3a840525259882a0a6a911cfa501923cf2908c011000e028a906c01d001e027a905c655088e073a8fcc42b0ede18dc3e24617888e4d722c2c41f10b9143e31a850f0c2e16128ebc41f238f0f4423451c1814a42bc77851bf841e112c98d5191886a117a8c4d1e922f345e467f415b82b64a0a8bcc305195144fe10a821305d90df696a837ca27b02fc98b51398efa1f22173c2e7245505560ad81550045095612a805f05d5406e21f8ec284cf1de4796425585e20bac37192c4841f00bc107826707a2) (ReplayFast.packedGroup 6 0x19aaa01c10503095006312862312cd4ffe89b9156a5174a2c8bf53fd8c524fee3b2915ca7cf18fc2188db3273b24049ce53d5885e1c6c3df526d885e49b29ddc43708bd0a76485829c8cfb18ec33e539d8e36391a9b5d189253e1592537ca6f27cd481e13780b7240d4c4610d83051fe94ac631b927c9d2b1c6c74a528b801e007461180a324871c6c6d94367883e0d9a537c4b5097a433a4dfc9bf00e629ba1b3c32107a20d9a4c7cedb131e07e448a496192c2297c04889d892e324444b88133128547760fd81072775461e0ff866aa29f1f344bd494da5d2253233ec47d08f219f27ddc1fd12f53b6e76d892903c6257276dc1ed03ce244240cc68910321a4437849f98c6211f423f89f881bb03740688eda9df334140e44591898e14b42c8430b8616461a4fcc1a51f75206679386790a7a297c77c89f9011a023c4b0881913b13be633c853d001e007497480a293f33c9c4fc8a3b1df23c9c0e481fd0cb2422c4b049f99e4e1a443448017001e27e42368311061e08b412290651371299e0f28eca940f269c0578a0693f3299c23084631e4e27e2846c659211318c433a49f98d221a2400b800f003a21749fa8a63137227e412280c1045a02cc73681c923b9299e79386910d12005c007914f07ae0f544dc822f258a47c40e48e5327d229ac0c3908d0b8e4224533514f9e4e24b403789b8a19711248c548eb889a23aa523c657148e293a851c659211718cc33a508988f211fc8a743878d5a0e1a80cc63124853f4e14682e89f77196430e4f8988a645d2525ca410902292a7b2c609224d3c9e23d84791e3a3c9634886890de13c769ea84b3098612ec8754a47892e291a25bc453227512be3179310895311ec23c84a9206612bc81c44a9895212dc8204f1b820e3eea77ac30d24c13ba62ab88729dc302c430b4ec988a6077254dc08d21951f5e2e58a9a87130e243eb4d3b809234ea71bd14523e6422c11c46ef8d521bba69dc02b02ea098403a4d2788462172682c6590ce9163e2c780e901a63d922c7cf8901a240622c6d22526d500c635580308b17162c7e9858f2089162e2c6858b1fb528d62548ec916650e36318838c8df7162485144a184b6012c250403180621bea515c04d005205ec03a49d5840a19aa47dc03f256123c66f9872b1a911c1e35384bd25690e561ca92b48df713848fa4487897a121a371cd3b0eee34fa2d4ca350eee28aa265d08927390fde3418782871b10943e04387851a47ba124c53d014a1cec39b873f04920e347918f111e4a0e1c25a84bd09863c7478d8f210dc220e492485e1000e12321c3ce370e460e1c78e86e11072492400886fb0dc61ea4790438784b61b340258e8f11c2451411c91f311c61a8c25085271e164814325843d070e1a8c0598c6b04de349c26384cb0e0d0e36124853d014a1cec39b85270e460e34239804d11e216a413486cb01a603a477e8eed0d463a3c25088e105fa47cc68283f7240916a629e873b014a16a2478c4b50b511b8e33780f2871b14f405280e901a60e342c98eca849314f4052873f24ce092478e838d81d23bd2124c53d0e7e1cdc39d80a524ce0e3447d86cb096a23c479286a30dde238447291f30746275437182491e411b8e9a18589009a4a2c2b691bb1e523ba4770838f00be472a124c6e30cda3bbc0e480d104923b324eac7ab1e3123c629e80a501d2034c4668eca87ef192c37788e113aa340c5c183f7098e18ac291819b114e204c44d885501ca13942a188f091f73c8c2d4c0e91df50e3637188cd071a3b640698f22871b0994134826b1e323c1c78e8e7d11f612d479387a31e4219b40ed81c91ddd09262d4805b071a0922115c6bb055a08aa250c6cd09413fce132825b1fe54fe632a84450ed61cac41282d4a7ef041c75a82b4a7eb1084188846aa7db07f4463474f8e3a1d3a9f4c659089a0772252c02d0d56129213bc35904ed47164d789b1075226b2155c2ab2389481636a9204a0073fdc12790028c6b18d42be53bb83664ede8c7866aa0f710943df47918c42190c83d87910cd5495e2269256a6f31b6c92451d580b647527c9c44703a53dde7bb8f92a5ef4fa425e84b52165200612182410d062002900c2290456001c34192c49c7b193c71e467f8a7219fa072c62b26f1033607280cc8f6f01343db41838056060a0a2c1a3028946360f693eca25b10fc9db4e838846489a726c62d1c990cee019833a881b106c74142bd881a00043818403057904e602b813884e3096c13850c78ca24632851c05922590cfe20c833ea12f106497b4909888224222c8c4470b2141ae09792009c9f10747275063a0c641aa113c6b7044d3eb62ed93ba9efb425c7be8fad058e3e2284bd0a3218e425a9f9c41d036d20f6109883ca7e3191c324864318c14fbe0688fa8a7db10e471d5157815e455a9f5c011000e027a9d6d3ad01a6037c76553c9807a123a99bd33720eb034c06f8ed69f8314147e04701a0ea4f240768f6284fb09f438053e9a17212b486053e7a1a612b486c436986d212329f2c2fd1a014f8e180830719b54f8600c800b01454f5e10893d6a41f109c15c920f05794f7e31f87c4a7bb020420753db897a43ba4cec1a513394f6638d91f8a7ab4f5487b84ad22114f5e10a82b8a7ab12d425e90e8a77b188c3108ddaa01b4ef4184900ca7a718fc8e14e5f86b6))) (q (q (ReplayFast.packedGroup 6 0x4c1a2fbc00f0bed04b6007812c8047003c011468989722cca33ec6cd00960984015867d04721a241dd80748d131aa491887ec8cfb012c3548261005620dc41d91bd074608841e3807485630ac490e45a9a3fa438a172c18b268a0b9427c84ef0b4914d62b991ce8a5f454459181f717590126015804900e9147616f9362895733540588bf488fb25f44c082f912fd11ee36586ee88f31aac01b828d2659100e2a485e10af906ce08381b2853f003c2278273064220d419181a9057a0a7c011936524b90a7610d829883cf3ed47e781711f71031e0638adf07822b6a063c3c7079a322a023c00f008e032a051c00b249d00863e587d11bc100760489330802f082c359803724f1003e29780171032179c06380a3001e11e400e8403154a29d4010914f25d20a7405389ef03ce2a12201c7cd0145079e24080911de5031e29788190042028c0638edb137e453c0f389f90f9a269a051c0c714763c9c00b85a9137e179452785e701461a4423d869b08f2296c3c1829d0eee18c429a8ebb21da291c8b040a3818e028a067c8b31139028e793851d0043005c58086330bce4ed47014017818e1474063801726e2206431889f922c2250c33684310c620074974867d1c8d005e40c8021002e003c00e89f9080619b432b80bf02ca11f44cc893125d219f47ea8f4d0146033c77344038c62458433b84030f861c0c4a6447d88fa12aa2f4c08f1d0d16a60638eda8b2b200c9798f7e8a5f031c28ecedb137d1276130849c859302ac16444ff8b2a405223fd323244d10368079059059e3db21d0cf8f21360b3c86642c985924d3a117c44d27e908b622493f4818f031c188800f25161c6c611907b139a108490b835908d9031e06389bf251614bc063822d08fe031c4df822f0a4e4a2c11683a11846500427f866b11aa204c872891b265610348ee895323ce278a27fc9bf0c8e504a23fc9bf0f96176c49e43a1840a07fc488439f883a0ad2123c4471c7503fe07f840e845b1a4400b869b048e394c11682450f060e7a116c2471ca61a4434d822d0f060e82116c2471ca61a4427f800f0d1208b406389bf08fe14743ff85a90de241922d4c1ff129114764df85e90fae16a4348869b0f1a437c84790a5049a147223fc6910d36091c729878d0b5213fc23f801d002e46fc060447f9ca6113406389bf08f211fc83f913b0316061c304857f107a1f5e2e987d6907b03447d744ff848e394c0078689045a031c4df8691002e1a6c27f80ab252e4b143c685a90a3a3ffc127900e89ff091c729800f0d1208b411780c7137e1a4434d84ff0f060e7c1d085a91ffe403c28e824b04a240843a3905487430f540a683a0873f11343488017258a0f5494b814d05be0e7a27fce530d22005c34d801d01824a5c3c685a91ed9091e27f80c7137e091c297c7cb12f5091e06389bf281614bc1178527237e091c31289c911921f2c503452f818e26fc28ec7cb138913fe3ff8423045e003c00e917f0c7e0bcc05184ff276a1f12117cc23045d12ae2558929209614747b144ab88fa24a428985151ed50e7e1cf91cc845f031c4df852f045d12a694d8616845f1a4434486f10042005c007801d095208bc187928b25ea028c41e8003151a26e44b08966895312a423d8479220643cc88a84ab14be2764007801d01463d02254cf2508fa1c0c3a442478f9627ba117c47d0ea1031e318895d13f239649458017001e007411791bf18464ba43a180c7014e0332117c9710cae091c2d486910d361e0c117895d13f207249d284b11519091e11789710cae25741c689f925161a4423d8021002e4c840b281c924aa2a34260891509623fa2117c9710cae18544ae838d084a27e434886890042005c0078a4b14824c8422483d102ca462c117824724aa12a44dc892d132629ac7f981331fb12906348869b0f0616a48df8a40949725c432b842513f21a4434d8469089611243c685a91483008400b816d0d22469400e80c708fa11ec7ed904520b23db4839900e92e319dc4aece590e0620643369161129b1d14000492988fa11ec81e8f610a2e410a48ac97103ee079448a46978cb2142622881dc88fb50444df847d0c660074257d2e908622404723447da82226fc34b853d095e1c7423c847d0c5e483428446978d2e50444df800f003a2534520895d0142023453c8929149614dc51d4a7994b62064348869b08f217942f38a4f0f0614d43bb8f3494c73fe48ad49dda0be094c83349679e2a094479f494da82226fc007801d01421f347dd8967129a292a4b3c7cd150a14b454b494da82226fc4a6896701164ba44ee494da82226fc046808f1299292e40c8ef70cde19b471891608a6b292c51d452f8a5e29e429a8a628a5f14ac2978a5ea827191454b54118d2e3b6aa07c5d523b93b6e3e887cb14b51a5e34b8691237e1cca555c30504363c1a4c7cf7f0aea200a4a1cedb131e250a494c1f7125116a62d487790ef62aaaa06c44303a345a40e8540b83fe07cc4a1446588461192254c4a908f611e481a903d09564122546c47b08f22a3425a837ea74b11ec23c90ed097a443a546c47b08f2439c25e910094231d8c9ea4931951a04cc49849cd885e4f5438d93a5276910360fd840c92a728444e68e5112a5502631281ff1191501e127800293930c1417f89c8a80b1c646d9440d8cd6463c206481d903a) (ReplayFast.packedGroup 6 0x42c41b88fe6929f032c0538449139e26bc224844b13e60be45188955129e0e344f7495588921a74349878514620844838821113de1e4c3e38e5920da1cd4837494f8892112c4f982f91462084c00689ef1cb21dbc38c8a2925ca289c127909509022882065c0a70896112422680cb12fe260c4c38981129e25f2065c0a7089611240658a1913d628c450289c1129f084c10882f9046a086c82e40cb8196029c22589551396253c4e349cb92aa007c0538449002a11340b1844b003602f421986930d3a1e144e589cf12460bf405781eb1eb5272e10980af13e20bf44e5891903d64cd24f8cf7b1f1e0dec7a7495593e2029c22580150036113405e80cb08921a2c34e89f9139e0bf40578f5b1f1a07943b887ff12a927e634e80a708921a4c3c289f10896005400d844d017a02bc4fc82fd05fe26a24fcc7791f1d27c6053844b002a006c22680bd138e27c4224844b13e61a4c34e82110f0a1de44fc821b135527e67bc907101ae3ffa4a7c449089627cc4f883170866247c09883ad129e2194935494f8892112c4f983ad062e106442c834102060414401894e93df1f2c516446f8c9207cc8ab40cb814e1d8c1c683fd01961f0431b87cb14321d9455040cb8ec628543b293171539029e0068215002a085c00d8425066e103c00080cb0e0611bc05349dd93ba093c84949e3801a005400d81a3013e032a494c44d13c517562ea892893c710948b849d98e8a19e24e4c0bf27590e7622186048403108400682150422006c188820127ad05a61098015003e085c0b2839d02d1249632c8015003623fc0ee84530181243648689249317080c0fb8958921b07f4486483d907a27244c549cd9fe6402c1278ffa939307f449f49bf8efa0e024b1c763068107b6327813303d9252e0ce865308c924864a5808f12c5083e006801b013e242c10748db8c62391429e871925cd20f60f881e512b1119626392b8885310a41d683a9124910a649083b314150e6e1868e94866f068c218917086634f2c16289f484f7272c48c8105129506ee4e68213001a084400d81bb135209ec04f8eeb049e3bb213dc1bb04f60e9c4d4800d042a005400d89e313a20c244ec89ef062625fc22789f9107a0f8a13dc9a90426084480189c9135106ee4e68215042e26fc0dd8e3104f626c42248425081d09ee4e6833103763bc471889bf0d261a2c34e821708ae0c1c7778313089e09ec2158a5e837726fc19886930d16003434e82170036027c0d181bb066e278c189844f086209ea19bd011060e26c422484648377003400d809f034626fc19886930d16085400a869d042e084452789b1060e10a47fa839b14b6236c227827b107a06ec4d683371f6d296e0068215002a006c228814d107a245c1df89ac8737084c10b839b2456114446dc9ab26fa236c4be4429801a006c04f8a4f13620c4c0d18a5b0852297e1e089ac94b7113c8b84a4f889245524dfc331042608449a489be940f084c1088eeb1dda09347784331939a084c1088a071dd63bb412789cd140e38c419886930d161a7410b89ab089e09ec2128a4b93621f344e04a07801a006c04f8431001a006c04f89e303461a4c345869d042e292c18289d9140e0c4a525c1a306621a4c345869d042e26ac503c44f04f5278e0d189e2866327340068215042e006c16182fd140e027c0d183310892108c2074331801a006c4e682c305fa281c04f81a304de0e9c10a82170626276472e8e611362105421b863d10fa44dc0868331081e11444e082c112f90cc61088ff5037610a47db83311359281e7188eef140e0c4a4e6c089139a45fc99d4a3b85fa236a4b4c6990d261ccc9be8969147625dc9bb894e85170a3c7fe828b20390a3e149828f1fe9291e38c917f12c529063a28002947724fc0588968939b27244e649e38892108c8b849cd939a0c144ec89cd0426084407089e30e8e1d147f9905305263fea4f1c2130422501c80349cd811227344f7897f137e27e44f14a078892118c8b849f985ee0f4c1ea89cb13a210e4209845f10fa44dc76189de93df1144976869304261a7410b89e3029a1e0c1d249e380de24624e6c213042a08448f889d905fe27344e3845105da1cec8bb49d984264004108824f1fe9273618482ff13a2271c225913c939308441099348938b113c17a49bf842608448014381862e0e024dcc08f011a2e3a178c2f1227e1f5a151c011000e028207fc44d0cb24d6c9f48e6d034a109472c918b08d20a8c07f49a7827e0ebc3bd843f2299088e2e382229333125c88f499388a62362300cec30a6618022c8c19d0b2125ee21186330f16449c9f4894d1cd925c60458e63253107b60f6843912cf3af40e7496188561f024aec62902164daa465c13311950dd6015824f0096451c11c437186ea0dc484d43739fce0dcc7f0495384a645aa4a6c07b0072003a4a4d13b07fa070a37ac6310cb210c4893878b262623640ee807b001d1b7e36f87c30dea04b2024c1710091250e02e91b2927b4134498c0d51ed924b607593ee925307ec78d491b8c9242843354493807a3f0424986c30f891a8637b807f09a9003e00786a0922b003c92b4911801e47b234fc00f0d3d20f60078c7a822b003c08a4155801e05520a5c00f02952066007938c8faf003c91a427b801e09ea389c00f0e251e360078e928d37003c6b84691801e)) (q (ReplayFast.packedGroup 6 0x67c80786d301da40820cfc04f2042015c07ac7472099036e127802b0d72001c02c805d1fb641149aa905105b60abc46e8fbf20b615440b880f501b5015e0229055049e015c015804b0d7239dc4da80e11e0600f403d850311ba123c01184f50a96187440691d1208a47ac3f5882900ea1a4c82882db0ae23efc09cc33b20b5015e35c84b125264112022c0e11e06013c810807b033e009c12886a9015639d473c802b09823a3c25088e311c20b0c8de9145018a0884148828704e2146c0229044809f013c09c9054809f013c81d86b300961b3425e84790f3e03b401390590e6e4132027c04b00ae4114125813920aa1a8c8b5804f20b2164c7b646a3805620dc8de849b070e3c0c03680268d43034c7b6413980ae411406992a31ed9015e09c8057096212b4826903b0d3f4b1c0a0405781da413402b814181be3c0a02bc02b0272092c963903b0d66015c414888501a647bc73f8f6d0502135c34f405780ae45148b5873b20b104e682a814101be04e20a0c4b520a904e678186a90daa015c1258e751cf200ac3509145028214447b682c300f6030402c8fdb1c6e04e403a46a18d52492a34fd21d2626029234ed0210da624f234cc0e1093a3c0c4a68fbe8d2705f40bb8fbf129a3f6a30ac007236517ae186916e8abf10c49ef454f8d6e1ad43de450b87aa1e1a1cac02d072913de30e80f30cda17aa257c02d0976157a204c2bb2052142a13dc53304f5088e21f8222836718a40d9440382164ff2034c6a300d106ee32481ba87f7012c4a94337866e1bd21cdc62d08050de620b93ec86d319547c9433389ee1a8209cc24b02710bd620c833285af173c86342c98c9a242215fc23320d50ade9e38368851f10fc99a42278776493210bc3e507f5085632592f8841f111416b41df888a1dca0ddc1f306f1040635a822681bb03746118625280a1f445b840dd8c461f2c65e40a780da058a04fc2c9269e3dac1638f5880371c0c6d94015803600548bf82f5086218fc9ce401f87520c5c9c84015803e029c00a8a5304122e9200ac0a7003e0034108801b002a080404f820f020203740dd81df0a7228f43e78a8083bf3bbc1088eeb04263bb477b81df0e8e47020ddc211001a006c04f80dd1dd606ec183828d147a25647468a42837727443e789ea820306ec05382150202256210ac211002a080400f87d1041d06ee108801504021c6431d801f014e083c8ca8211001a006c04f8eeb1c6606ec10a83db140d08564d88945135226bc4d691c5082e189421a8317051e38a2107c00d0036027c1088973005e28544f3808b1dd6086c4dd4201885e0e6a00ac20f014e007c00a8201042a02cc4fa87cf1409085652187cf1525080650080b3151d005610080150036085406e80c11d95085610086990d260054108801b0e3203047b48f571d960a4c39989eb138e4ddc4ef4201842a0844217871b057d029e00f800d042a085c00d84251252308c8df937d08aa080405080a701ba0bdc2048e311d96103c48c8461140e26ec4d582b712f91026204936c88ab308c212863f24fa391a204c1ff03e624fa198c08d12710bd66d9820e856f14e449c427b85fa02cca0442078836231a0efc9bb13621f3c4e0401f803618c4257801e824b0d6c1ee4101811602344e8890b1479037648f89208197022c99740bd8a9e3f2200fc6310d321a7400d80bd003e20f44c581a50cb2249433a86770a7a135430e8f750bce243200fc0bd25d2083c006801f042206ec06e8101056e049406583dd1de23ee413d808b040e023c52341018c62005400d83fd0f86040410982110e8a1d048f88a4a81bb02f4974820f0c62005400d80dd05ea1f043de871903be040633b86790cb202fc08041df8426085400a801b0e6e1d1417680c103be0cc217ac20f017a037415b92e90d16084c00a869d00361dc42f38e4d0cf2236c05f82f5227a0cc64b4891f1dda3bbc1988eca85eb005400d80bf0426085439f82f506250ade9748631001a085400a801b08561a7c3e1861513c61d1433b40dda5d206ec31886990426005400d83fd0f861f0448084d501ba114c05f82b70cee040433c42b78e6e1d1417741018cda427206ec409002a006c060845511fe482432c8e4d020102f610786310d26005434e801b1cb246fc49482b70e721d1405e86770cae1e0c84e894f125a1f1c06e42b7842a084421282b7014d253e4d181e512ed24a60d28928927311bc05791689247105c31581b4923f022c4ed491993f602bc4ca49178a862572147c19b10fa21fc0868813050a4fca145c28b1dfa0a3c775828d1ddd1e1617d845e844704fc111447d825e1662214c63b268d0dee17d8e4e83db17440f64373811606c2141c7e505050dc632289d4858b1f448c041638c7e06fa065c429141228741df8922814f253c06580a7089611242268693002a007c34e8785058a27ac4d18a0505fa0dc4975816286e3084c1b883d71382255449c42c58d3a029c22486930f0a253c065844b089a10cc1098015003e11b41eb816306e611f432a837b1356245c3bc81311fc60b141638b1a86f7084c108877906f6247c0988fdf04963f8a1bdc21305f208d448c81311fc50dce1b9877906f5255611a81311fc10dee109909b1fce08d44c08131123d0dce4be89170ef204c47f3437192aa0dc41b98fe486e30dec1b8909292ab) (ReplayFast.packedGroup 6 0x403c12b804b005240ec0168e751cf21acc02b849d1f7e00343f687eb232646f48a291f31cfe186c1748221252a189c19783350056413403592a3208a16f47e592051e1609bc1b785430c96131c403406b850200a481d8e7f09ae186c8f991450066403c359820d08e239d473c8f6d00c61cdc0138031050e1c147819211236e411436a85bd240a1f54165854310f20682034c54701ee38aa031d00f20b21034950402b805240ec73f84d70066403c027902101c21a24781802700720ac4498400d8066403c02580292076015c24e8fbf04ae0e9c0168e8b1a7601d48288fdb02de03e41c590450056413449e8699001a05a43c785891122481202bc033201e013c8108029207612e407a4049895a28aa019c033009200ac7ff40499cee012481080df01a63c0c7b6803b25110126369819e80674134076869c805700a481d86b30e82009c39d874720b24084379825d051a3f4c41688610e1100a6014803320aa0b6c0158fff11fa414481892bd0f4e416a015c03320aa00ac82292af201e012406d91b680933db4019827120a900ae0199055005609741279021201e1b4c125402b805200cc82a82db20a212cc02684950056015c80780491fb6162c0bb80750fda1fac8de91f30ada1264367905900c63db428a817d2099018e36990210e6a0e1c013404980ae403c014803320aa0b6c82888b12062012495e905a80af00a4019905505b64144259806300561ae40208e7726aa1b547ed8057209a4b1c99f84ef1e06237401384a70d5a087c149806b10520dd40b7914506d603242de8f6d0586075c08b4057805600a4019905505b6015c8284063805200cc82a86b90082123a02bd3551fb603547b6805900ad0126358802b03060ce4130882a808b09a44679020806700a495e905b0f4a00a495e905b00663ffc0a18573009100ce8188045201e00cc25a8290806701148078213006600a495e905b0082018c03485731d0a23749728cb10d061a142f8862f0eca2444646406980524af4024905a808b00a495e905b008a018e0c68048808b00a495e905b008a01263d19050808b012401480411cee15cc74288dd0d06011425a84c1208a4134087919e808b00a4020857325ca009c742804b0d9a00cc73b8ae1008a018c27e84ef09f203f478184f7043e41144148e3701f23f6a022d04d008a24f2024c0330052004c024904500ba01847ed806920a2018c49e4069898605dc5704063808215cc29a8e85024e0d5427e84f903850126009804b0d9a00ac0198029257a416c35284b515c208cc82680491eda01647ed81771c6e4144414919d0a69012602790210a321cfc82c4033805209ac818803304ca3ffa019c6c711f500a6019903100521eac82a403384be408401490550066010e36582e3208900ce12f90211cee01a480780331ffe010c36392911d5a016c78180c91ed900ce034900f0052415413280c51e0600cc0149055058e09947df82510982201482691bd09fa0cec9a2905a8067097c8108069201e0b1c02488cf20b200a482a8265018a3c0c03680270de61aa47df8033041626dc37788e3237a4b2419d82210eaa416c19686c326cd0126014905504ca3efc163806300be41147ed84b500921fb48de82af0271031612f902100d2403c7df80c5030201240648fdb1eda389c28e40c5805241547df82510982201482691bd0189094625a904511ce161c3b092df1fb501a601490551f7e0acc7ff8251009611ec0048007007a3c0c034905b067620a48a2823701920b0c0608f6c80d311ec01e8f0305663ffc014905504a201a41638fbf1cee06040708049209a0b947ed418180524154354818088f70b1c23d905b09371b0c2b888dc84670114498406985663ffc014905504a208cc02584b50982411482680690012001c01e88391e0603144149145046e0b0c060840c818b0b1c7df833b043e416c2df802680d30b1c73b933f004e01a414082931e06221c27e86830dfa4844278856f01e6467a034d33f004e00a482a82511f7e00cc119825f20420314414882d228a218411b873f20b2103403484a309ae1a0c24742b380860acc82d847b805211e63ce905485c71b34364900f20b2018c46742c7a0a200a43d4905483ab03040ea93dc84bf097c7ff80ed01be41349658f0285531eac818425f81a63db401490551f7e00cc12f82e3004e0aa447191bd093603147818281007a141490e42a9a0aa097c15482c720890aa602782a9201d0b8e027900f20aa097c0198387237a238c16382a920890b1e25a847a8553016c8d34291a4ce4112144c743004d05f6963817c805300a47b6827181923c0c963893c84971d1c49e419f9eda0aac0bec0c91e0500a6014805b201e036c7ff817d01da09c2014c19f1ffe010c01490510286224c2b7824b204239dc95f91b7208a497c92d8291051209c2148c6d725810a26810900f20b20a248be84530e3a03bc9304289858e144c2588d5084974bd4155925f05521d1c2f592bb018100a60cf8fff236e4114014817da04204861558f0301c203d2014c19f1ffe39dc95f900f04a63efc0be802900964d5414484b31fb6162403a87eb228a0fec82c8253009601d43f591451f960dac2de82c305c6075c0ea873505ee010c8a285bd0586497c92d842723d604849ab419f833e403c3699021049609c634f904c8497))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7720bbc4fb278d05d638e830a82e310c49e9416984de0bf46b0415583fa18ac464414b805e36320a3c14702962ae40858b34829704140848bbe828f2e7458781071b11005600a894c8283005436f4139802a25ea096c015053d049e00a8914822b005408a4121802a0552087c015029503f600a881881ef00543eb40f5802a151206dc0150e25035600a878c8193005434d40c5802a1a4205ac0150bed02b600a812c804700540114075a59e1f02035c4c7042901a618081fd1569018e395920680b7094c12e8f6e80af196465740538c66182a028c0af1d95013e3bd800c809b1d0c6d9404b84360d12024c3bd2789010e04892a51ca100d63bc800c806714f433b40318a9217842dc402d88a64dfa014ce5b007e160a007c63b0f8900360069055005240ec25e800e80573d940ee400f801e003482a87ab006240c2007c02d20b601240158f030e8a003a016c00d08f100ae019800d20aa00ac7ff8045055100ae014903b001a41543538043208a0124016802b23261c1c2a891bd04420cb496c8745094600d2024c00d20aa00a481d802d0056464c47c84d7237a413426f919b1e06009c01987ab0f3a40c482d80451ffe0ba414087b90f7624f48e180a4808b0d641a84033801a00cc82a4043801a4154014903b0056464c38385510d9601248108043201e096c0224049801a41543658029207600ac8c987070aa209a4022c7b720a223b4365804d11c223948f983a32686121c2c4816f0bdd010e0069055055201340069055005240ec016802b232623e4353804520b2012482680ad09be466c02140498e8a00c60069055005240ec016802b232623e426b91bd004e00c4781879d20b609dc7ff826505d20a046d980a4808b23347b680d50e7e4132021cf03004e00ce132849f1ffd00ae00690551cee20dc448802b204200cc135825b04ca40c48078fff24ce41140249059008a010c008800725a60d4c13f8388809339dc0288f6d05be016c0a39290806700ac81088e3005240ec0069055006623b2021c00d20aa0b0c1708511201d00ce006804320a900ae47180292076003482a826910de034c82c8f6d0b26411436588ec801b00cc80780292076003425684b9208a41343a39021009e3ffc35d9292801b00cc807802b001a094c02b400d805240ec019900f009200347df802b009616a43558062801b00ac00690310066403c47e805280c71cd4013402b809200348188033201e012c014903b0056009c3558075204201a403588fd0d161adc7ff905b049e156473d84af0eb222140bb8293228a3f6c781894d00c501d6024800d206200cc807804b005240ec129804f0b523ffc47e8fbe80d7416401580270de600a481d86ab0066403c3688049001a40c4025802d041a11c473a8e7900d223f47ff824f00d6416c2ac8e7b095e1d64442888d02ee45143ea82dd046e08e43ab8221059a4e24432838080d700cc807800d206201a447e8fff049e416401580270de600a481d86ab0da2012c106847100d61d543ea8747110a1a24826406b86b61dc42a88579072a05bc98e83e280d300cc8078049005240ec01580270d563efc02585a9049e04847ff402b8066403c0348253005501a682c8049001a40c4019900f009600a481d80691ffe23f47df85a923761abc3f5905b228a0d641fd822b204101a6019900f009e00aa024c033201e00a481d80491ffe013c8108747209a01a482c806b252641142898a35051101ae014903b0d661ad4013868909ba1bcc44440698066403c02480539ffe013c02b404980923f6c00690310066403c0258029207600b447e8fbf02e20484810825300ea1fb48c9838320b609dc0a04049a0a200cc807804900a63ffc35d812120420fec82c86d70de1014e019900f071641140069031031600a481d802d009e1acc12790211f961d1c1b5904d07be038406a832d1e063db4110807b00b24e7a024d05107164114019900f005240ec41b883b2326225478580491ffe013c73f90210a5a03d2024c837232600cc80790510716411436a812f001a40c40258029207639d473c88fd1f7e0e0c1c8905b0d5609dc73e80271e060ab4007c0df20410036019900f009600a481d802d1cea39e412b800d1ffe012400788371076464c1d188951d1601d4828816f02f605d47df8fdb01f20e2c1a4904520b6481478586af0c9647d495a84c70c4e15545314049805240ec25684b9208a413495187470069003e019900f04ae012c014903b005a003c442888d23e61fc4745807520a205bc0ba80691fb60e2c82286fb2409003e007904500924a9c7ed4049801e41140068fff0066403c12b80292076014c36890590e6a009c0188f0305564a8c01ac6a12041003e0068fff0066403c12b804b005240ec0168e77110616f47e58fdb05860dac00788970fe23a2c024807520a23efc0b7803f01f20d2482d86af256a1544095834d06ba00d4034c033201e095c0258f6d00c6034c02bc73d204100d602c81d5022d003e019900f04ae3f2c1b685bd110600347ff92051e16003c013873520b20fec015c7432041003e325804b005240ec016820d1cea39e435584a523ea150c31384c7001e21dc3f687e11d16166a007c4c70c963f6c1088029207611c473a8e790a86120c31388770fc2166c01a8fbf00d200fc3d78077016a003c7b6400d8066) (ReplayFast.packedGroup 6 0x165c3f08903255222fc3f184750a421cac055899313ed0b5e19c8239148a08845268a59147211dc23a80b105ad0b7623b84750f66193443942b3847201c451c406d80da08e452c806d05ba29cc1108aa90c5a0acc49d85e70b9e4c8468287871466269454a877b027e26643968fec859711dc23982ca85bb01b455140cb84422aa2036c22105ca0d4c1aa806d14d22a644cd87ff05ba08843ff8935131e50140f582de80db0b941aa87db0112032c0d6847108ee11cc0368a650eee173c2cb88bb11363964a02870314f62a1c29484e680db1f6c4c78679144a19e472c806d044211c4239877725d21d14908918b236611243c390ec86ab0d4c06582e5035a088423b847312da257c4b789410b9e1ddc2cb88c1117221b447a838d23ce1d8c4a889a712ae4c8448783c70f621bb44a3435381960b94110813912da393407f42e5819608e4524895b04720b944c6898f21450b961108239149a193423b84731472173c3bb85971176226c23883551b664ba451f870313a614dc04784e684af07ac12b41ad8442193432a896f0272266a065c23908ee11cc17283530c9a1ddc0d68a39149228fc2e785971176204c1aa898d047224049748e4d23ce10444e98927141a07dc06543558c9a11dc2398777047228e42e78597117223d43f089030c5a111c3e4872323ce283429e87190f7a1d243b186eb0f620f144d941ad835a0d4c3bb864d05ca11dc23983550b9e165c3f089031846265c22387c9237e27f43958a7686ab0b946118a5c84a7111c0d7c1e31c7506b61a9877705ca066c11093e9025e094c84680ff089a4fa4238858d001a06bc0d685e7031229ec7728fc50a0a39621a9c22105ca29f411082391846293219dc44923ad0b960cd862b06aa0b941a9842106ba0db4110819b0c560d54172835308420d7454c862d0cb20cec33a436d844229a4315819b0f6611dc23984751336195442a8a8b114e14a4290851f015602dc39184ed13fd0d761aa8221069a094c2e785d1025e24ac9f481c904e213345114353844227941a989d686ab088411c8a39149a0d4e2e7834c85cb0b94846835284a71ecc23b84750c9a3fe41294353812218ac0cd87b308ee11d41a9864d069a181c2e7881b039239421a9c62b03361ecc110847108ee11d4534899b0caa21d444f8a8b0a521392172c62b03361ecc110847708ea170419d834d1532266c2f38655126a181c0f182e4869b1ecc23b847308ea19343bb908286771704315819b27d204bc19d83498f661934134433b84422a642f380fe855711248e3425b8c4e139406785628443096c2f2833b05560884038892e84430aac12d85e50bc20884038893286171c0c72c422186160882155c30b0676096c2f08a5d14ca0886313822104b61704238847708ea39641c687030ec60aaa185c33b06920c2c52e4349867614dc2988a76867718bc019c65700650cd610685608467194c119422b84562982110c23914720cd41104339847228e419ac5311489088611c822114890b8e0bb93450f79088611c82e3131a096c2f289270bc229242e092ed143e08843288a58844308e4238847708e611d419a88d90156148445383370f12088219ac47308ea10cc2298a5913ee1de439588aa85c7096c2f28239124e07ac11c82e314b108ae23b847308ea095c058865307e208aa185c52d14c10b9640d8e5085c7111c12b425b8cae422211cc7cd04720c2c0fe897884731f3419c825b0c5e0b942398aa90a7a173c11c9047242a40fc4d292490e5a46cc02e86db09823faa11cc25b0a7a2aa431783350c2619644d282391276179c38c82e3261d09a623b847304d10ce632b833584b60cbe3178032864f1b0c443430ba80a096a174c76503a9096e12d87cd15050b963e68a728063195c01842e3a79e1ef4170c03d22910b7e2388473207e40dc163d24923661a0c003848e84b70b1c33c87cd058e0b7c851825a85bf269429381f105bd096e12d8a7285bf269454a843904ad0b762e785dd12690b6e2db82cd8dca128a12dc25b12f1095e0588256858f11c423b84750b821f341638aa9059a25e416d8aa30c4e0b744d2821112762c0450d87650ac236cc8bf88b50e06022413242dd8f9a0b6c1668979058e135c32c8aa908e217bc580914b10064acc50d8a330f0e06341e0877b21a90b6e3e68a730bce01c449d42cd8f9a096c53942cb83061c2a12dc53704b50b1e3e685e512761f34159c07114e50ac63288a8a84e30dac13842af89164f1c36187bc855b49cc2b142ab89c6033c2b042118c9e08448cc918c85531854246429f882e0efc2bb87b485234c0489342898336215213fc76512b909c63c3877d001909a60c188bb0b3109763bb825d03a9099644f84ea84c3269409c897884bf18c433b425d8b2e22e4457425b88e211d41bc862b1535095e23984750ca646a4761425388ee11cc3bb859e84a311cc23a852d0a41092e23b84730efa167a11cc64f231a174441087e1042108de20b8604846711cc23a80b10a4108ae47788748443256c31481070ac5087e238838d0ec60754081911b0427308c4b2421188ee11cc0998598841b1d8c1c6420b8cb621a20ebc41f240507562b385f50ad5068607b81e0833f09cc1ff8327057217ac01d8022830711d423b8854830317d42f987770b2d05f61da83bb075e2c320bdc6590242)) (q (ReplayFast.packedGroup 6 0x111c6118a7f043f2a442968256842b01b4109c7cd03aa2952108c651152107367e0855e838b01b455681c5008a1f440e6863908e229647bf81d50ffe308c4d2893b03de42044c786e9206d07363e881c5008a11c423b847514b22a8c7bf81d50c421d8c4d281cd0ac2067432488af10e618fc0d1847108e645fc4018e711cd639bc2b980f309ea3a120eac65b11d611348bf8803002a07720e6c1cd040a24ea0e6ce5303e626920e2caa90037006c022c06d039e25d200dc045280a073400d93090359006e0368a7f08ee11cc00d88a511722a4432582510b3202ac05880b3025e267c8428a02803718fc2388475113222bc0ea81c500350756036847108ee040c08d8563153d0736022940503aa200c321847108ee11cc081811b035a29ec2b188af0f1222e446a8599025e0734335820903e628fc4cb934d02e241fa0eac0450c8611c423b847308ea14e431188030206046c08c917f011213940ea8899113a227c50988b910b60fa41fa93b91efe1d8c3cb8340838b01b4044808f038a10b44f441cd8a6629da0d6c06d035a2a7c3138a7e835b18843118a7a8037006c275418188a603dc0ec4045808a24ec03687cb126d01160d681cf008a06b40c081af8fa2084a0c0c12f0266085422681d903ba1824479807b08a901160d68643030211dc23985991176230440781cd039e084410a844d1d064e1c1d382f71efe36cc9a68f53100645fc3b180450e06040c04481850cca06bc509909713c106be4018f7f08e2263c2bd81af20fa270c4f6821b143508563e589a4842306040d681cf040a0842109c7cb14b10846238880304223dfc524898f0af640da108c47308ee190c2cc88c1101e200c0818185262636cc7bf843108e21164a02921f1cd6399c80982690e8a198c81a41cf8f9625e20e6c47308ee190c2cc88c1101e209c0ce821103de073c1f882690c3e188c0e6821312b507360f781cf086607340f780b1148a42042118103276606120d6c18100da25d454f8aad0eee200c218863908e211cc4c78f7f0f861d9c2bd80c521d21b9487c418180da06040d68975042a19342a8847108ee11cc31f84312566449c8bf81031f82003c3b1825c842b06b42a8858900da11cc23a821502e603ac06887ef1521085603684710bda40da0d7c64d0f6611c475b903702e609a20d6c7cb030325e423884770c7e10c40c08621052222d444f8db30e0606b4a028a82835b11c423a939509d506060368aac81970424174406d844206b455480cb035e06b40c0823900da11cc23a8a7312f209842118a9501623a443f78a330266133449d41d588e211dc23a825a819706b403680cb0b8a29ca0d7c1af019706b406541af835a06bc32781d5042a087c099893a843f08e40d681af03aa193c10a813f264228ca10ac06d0c5208e4238847708e6166445d8789066907562e3806c835f01b40ea89910b8e06ba0eac06d035a17144d281af835a060411c806d08e611d473693e9015604bc3f78a94835b08e4036847108ee1ecc0d6864d03aa066c31482dd115e06bc10a85c506920b2c2b18561025e1df4081810b0ec64fa44c483671309085632687b3030622ec11c806d13224fa40978349049617245119225125506be0d6864d0f6601b40ea86290336060c40f82dd102208e40e38447035e08540e4892b1d52462451192f1141d08560ea81ad00da18a40cd85c5069907560d6864d00da075410f895f12d6171416b895f047211d44a082331cda22fc05587e30429087e10f862f03aa06b4326823900da04e411589910b8a0acc0388912845708e410f862f2102040c0ea81ad030201b42388477033a0b7445785630b82171477c822a843f075410f4233847201b423b847312be25042e2847d27d1087e0d6864d0f66060411c806d0aa211c423b84750c62396438193c7043e17042e28ef914ba399c87e421f84720e343b18e590e061934036847108ee11cc23a8561115e22d445c82dd113e16640ce84e3025e4fa44cb41d5835a075403686270c9a08e4239847504660a244b281391a4e087c4cb89fd115e02dc39588a50a490a2661182388467308c53b41d580da189c2e085c50cf2257c5128a5c835b1ecc0c0823900da0884238828912de06b431981392102266c08182b10c4e29f4512838d151619e411987630b82229c3c481d48563088411c8139133606740c08183114e08cc54542898f66060411c806d044211cc23a819b0c520a240c188a71516148428f80ab0e461cac4ff844b10ba0c3c8d0428984420ac20c0c28900da18a43138239042608e41c68763084a149c144861f0cf2170416f806d0c4e088423884732102040c0ea88af117224040c08a7c85bf0a2403686290c4e2a0ca0289788513149c11086790b820a245348a730c6219dc32c82d713210a2611c8289152a14a46118a828513149c31886770cb2190433c85c100da154411082890bde0acc16f819b06990b7e4a082d7833a0d32159c23900da11c423b84732102108c08184cd0ac622bc45c82dd0b2e06743be8988851308e41108a8b0a52308c53e423980da088411c847708e611d451c8a4d0b8a0acc4938a590f66193416b898d0cb2489450f877d0b2e22ec16f852700ae19dc4ad861f05110b7e11c8a45047229641108a4d0566249c16b898d244a287c0368a390b8a11dc239864d0efa) (ReplayFast.packedGroup 6 0x21c110828d060e006c6888b8b180208dc68b428d986a379405883f08443021c1ae92e901320b2c1d18ddd186a0e546f2408781320d7497480870442489419a4221a5d20ed497482cb0c62377467e8bb51bca2cac20e862b1ca2205c40a889f10b63afc381828d0f7a1f0c3b1842b1b0204141e38344810f0d7432c92e901320b2c0528631010e08849128e4d1dde19dc3c38745049200343e18eff0302104421587c7056508869748631053e088433842b397be367419b8e2084430fa42f7838323ce0e041598e4f0876088214fd2e90c620dbc14f83e886df0b2c052842b23ce1f0c2f787450e823c843d48f22853f0dbc315822108760a7c038807315c90a7e59b829f1b1508861108b5486df2afc0388bc08567347c5c58af519c210ec1b740879bba33f45da8de5010e18ac29682b311910fc66ee8cfd176a30d42548df287d31f3470a435f9e861f1c7a24087810e377467e8bb51a923794315835e81330d74974809903120e8c1dac3070f9a347a1d1c01b0f9a0e6670a8e1b18c2347c047852d1d45062697490a3039e200c0b8818911fd08860388e0681330d749748ddd19fa023c6f28099186a0e541108ca6872b096c6f94391944a19e21c5c3bf020a1c3219bc3c11c824ebc40983ed1c7102666f9833708a202621c1c7cd17bd0e061e683c116250dd6229833686df18ac14f436d8a824ae21aec35d1be21f347124367a6520b02195c40f06563dfa1aec7d106990d5692982ee86a744a41bc434d8f9637ca1a4c88f040210bc38c85eb0076092c9384339a46e3ee219ac787001a060418383319be61de46d4422186120c1467e40878442021a191c1fd03e22d9a172c317075e4eba0c0c2e51a3d05260f981ff16cd043e16b82ff012f32643bc8cc8810f335c1808cfc8057114c139842d012e00ac0c080f7021e021c89d402b8292044401542f1883606da176c1f30a720cc2174c2a301dd0a4611a9140813302646d44097885a025a002c00505210b963bc8cee85bf2e9c5ef425d84ba304c0598c5285bb455c956929885af35ac3bc86e28427084c63042cb8596023c0468b8a859734440458bca856702ac4c9425b8a5a02c412d401b887610e463040178036005a158c01b0fb10ab600d87dc8523006c340400580360012144c42d039909a69408e0684cb09bc17e829a84c31dac6f2424b88a6069438e842704e60c3474b8ef522da026c125425d815e02c46af425ba2d2185a125c0d506460bc211cc317250908ce6e48787256e0032115c5390cd508861838c68843f07cc1028ad084271de461342118422335c1828c8484230bf417f8c7080bf4c64120805f20fd073e32c859521110736319878b224e00e4228817b00f623620e2c0db033d06be31f927c8327131c3b580b70e56450a07fc659089a109407f847f2111060e401811122fe4c4c0c08095021d00a61148fef005105d60de8ff481331e1c01a406d8d86122a00dc175184601b43e58a830036026498e86370306064a00dc06d03fe006a04cc01b00da189423884750e061c6c04c419380da1f2c0ba8c2320f64c743b1863703262a8c18893f5038a11b42038a1b06b244c20c1c18300d9064e00d806d0c4a11c423b8a83154627b42b0929f1ca1060e2e987cb154505d60d7806c813327b40488e5104ca205a036c06d013229543e68aac813301b400d80990c56308c53f409980da2ab43d9801b033611dc23a81cd10e621c40c18811120e21ac45d8099126e073c553817503ca267c2268a91045e27a420e808b0372040c98d8a17042228bc220877d25520c5c12582cb0e461cac403812f0b82280c1368193061e0bb41d392da84230f540a6818e82eb01b423a8477155a1ecc00d819b039a21cc40890e513d205d4117899e82eb11d423b806d155a1ecc00d819b039a21cc408802f142e106c0db8089040e29fc87289e90c0e209c16081751405073e036847508ee2ab43d9801b033607344398811013224dc30388271ca6267c0f2822a8133006c03681f70131073603682111559071600d847704fd03d607a861d0dee1f0a053c105078e457a04cc7b50441006e0368099155a026403689750036029c4cf8431038a070449b85d104262a9a0e2c06d013225d47bf8db30d7a029c4cf801b0b822a7c2ec85c7126e2a9c17992ed0ee249d43ae9240814f01b404c81c5126e25d400d8db314da173c2eb8aa7153e2e4c08d80a6838b0264036823300da02646118a7f00da0264223821e8133073c3e58239038a006a022c431008a02640e6816284af1adc35a855e84a307041fe91748473006c3e593090bb624ea10ac03d243d07162e98aa2835b196c2a486390346076c4a488c30191011602092bd25ca157a00dc01b0f96071200dc1c5008a006c0368aa7042a08e449b81ad14aa07c44cf920922fe01ec9f341ad80da01140e2801b154e08540368239126e394c4cf8655033a1ffc3d988030206308c0d6423980da08e41018a54847301b40ea81eb133d06b6036847108ee11d454f81ad055908560368aa7042a08e449b83c7044108e631f821500da08e48a98a16847301b41e289bc842b01b410a82338f9a2952115cee11521085603681a308e2108c10a89370ffe18fc401917f045640dc7e08db2845711c4239818d204a408c2d085a70732124a110c02f142d08560368215133e))) (q (q (ReplayFast.packedGroup 6 0x1d7a24fc76320f5127604793cc8937176c56a437f86fe135224cc3c72805124e046808f16f9123e5a58b090ed62b521bfc6ff081d0106020837e870307cc1c04155860e0552034c20300d1016e02d8618814f106c05340cb8bb2032a0ebc44903ad05ee228817a84e31624138447f888211fa1a8c43906a1121e0f8931484ef10bc13b40878312021a242c5cd0f21120e0f9893888ff04d44df447d83ca181223dc1f30c01109e20e8970825b109c09644798c4a461a23bc42f0e361f1219ac7d1066a1f2c6f0401d8252007219ac33508eb14ac11844739ca23402002c485090600121bdc43715862d0c1bd8af8866b1f4419a447195d6394455a440d8cd6235c3fd808f05fa03c219ac021046211643228623046e0cd42ed89d4866b235444d88d3114a103419a8db324421c0c2f48d00881b103401044598f963532206c237081a062411882110c8a188c2ed866b11aa204c72887cb1a0110363e8840c88ab1f2c61c440d831208145928aff08132bb45938169165d0ed63bc8b1886b3188c3fc87fb1136235c27485ff0cd509f69f28d4c84631f2c6f4416389a609f201fc231007e00ec0b1404784e6011a15ec001076a0af2152c2a506b21efa08bd009022d0fee4498e490571062619a912103110fd63e58b9a87e3090c96986dd0e95062648583350842062432f83f108d61134061829f0a7e3d8c3e5825887e30c4419a41c581a612f42568fa2808f08f40e28047081d0fa60009353076b1c0c9b441c5865208fc0e243a39c26366c1038bdc873b02cc5f643998c4a503a1cac7cb19890e16304927a87073e4406990aa86ff237c95e87c486c72e846c9808d174206cc58b42639b261de46b9425984b202bc1bf425998ae02cc60b424d86c6093412c8262849b3fec126900a824f3d44226865b034a077409380830b49069e0d388328703192440e846e86ff02c46b14335921606241bf87d10e3649b48f38db30c3e008429c87cb177237bc6f485d30c8a19ac46988d51026226c19a437f885e1c6c9ea837f04e60c3416c437f8fa21c6c6d9818900420dfc3e58bb91b0a35346f48c3908360e721bfc71b031236cc936863725da1f2c5dc8def1b0a0b946d6436f8bb62cba112c0d504490da62e98dee86ab0cd46f442db86aa0b6c6184355816202cc6054225861a09cc2138ef50572483c3a582a3044a0d5215bc48b0d860ada1aec5db16850d4621d843518550d2e709810716850cd6312819b0c8a231c04684c701ca0fac77480a885b702bc6a2414382860aea0bec14f0cb60b6c920402d84e600b204dc09b081105860b0817d066905860be834a82b305840ac802286970f341e08b0a866b2c641e38d6e86470eec64842bf86420e920ccc7810efe0662159c37f097a12d487341578a66055a0d0c45303410a7e29d85330a7237da146d2670b2645f200cc0190a9a3f2213bc71b0bd509762e985db16a1055e29c8e0e81ef196c229913b03ba055c07b42518c42188c62441898312490c0ff81f304431f2c5b54189844207540c442218442082410282378f962cba110c14f0312097411b82510cb6088212ed2ed05e60f6a11bc119031d08860d2863f22fe36cc7bf83330e3e478a0c4c189042708240ff82118f962ee20c4ce53013307fc10280978f962b0a043c017084a1c6c9ea80870bd6456413b8200810f242c043801b012e1f2c70a8c611ad6332417f82ec812f1f2c5ef4087845e005a00dc017084a068c31f801b010e1ffc8a988f310064c747bf84cd06a21af407d92d90ee21d6c8df8c2324fa0a9c0b882110486103c12e8099012e0634230858f0f2a3e3a04bc46d0e8a1d0c83280971259026600b8087237e006c31f915311e6200c21284cd263a3dfc35e87ff0ee21d6c611927d034603ec153840f04ba1a5496c8733086608440b8800d07321f1c7b54087803618fc0d18017084a23cc40191bf184649f49f38171263a3dfc03e871506c2026422491d308d611a41a587450e8648b41c486790312087c0434189939a1e645f780af1909026631f801724fa200c7bf8361003623cc611921124524f9c03e931d02e246fc0d1842501f6103c3c382110482097404c81890c3227c464c41898f0e1d142308743125a419410981eb15c9026600b91bf04ba08442198c23001a0e647ad8f591eae3d343e3873908c2093c15f902c810f2d4c0f58c5e80ab0d5c70f8b52803718fc00b88f3210211340d18425184649f49f38171242211a403e907f081e0e148e540178036021c00b8323176a079461a4017810e006c1ae880322fe022404c93e7280a36cc7bf807700f601f43818361002e07c41018c0118a6312c568830716024c2460e8c590c4e3afc4518849053a2fba00bcdb30e221c5438184311efe4c4ca02921f22fe02240d18631186a37946ee819d03d614b40588653098e2cac58093091bd6189c75f8899226e229429185210d9e4b643b88df311e202b43aa80750f660da4392844f2572015419885471f3a005c7bc408780360d743188659013206240439225211219dc726853d014a0b2c171822103fa0e0a110c7871bba374c6f5833109023cd20c4d17f0312025604a93e6831306241ae4099a5d20d72043c08703fa080c55f4087976a07dc595401b86ba006c31887190f7a14f433c86770c264c3c283803d0935006e1ae92e90132) (ReplayFast.packedGroup 6 0x2b0c7288817108a105457483991c9e0fbc92c84850e06086c23942ef85de49221bdd3c702a61d4a1a9c0c50f85010e14b804305f72c943e68b4280870e5420482fb06a60bec31887cd15860dec02183c10e0611ce8ca8b1685f70bec32c81cf8c66068c03fd0a3039e4f9c8bf817100fe16940ed42fb85f62be456282c110461f8c9108af285f709bc17d847315aa35845674473811e36cc3818fb3107e44dc160848e86a70dc45798ab306020d4a233d189077a15da1b3c7cd15f10a5e23a91bf160e11d414b831108422d040d7927d25621c6c56093d50c3e2d3c3b18367089a119c1d3802f011a2c5409482f10836042c40a885b068a086496c8ae705760bfc1518245049e3f0a1b3cad3062211cc58a8ec716ae0d9c58f4473a5622d3c0d78ac1231211cc408429788ea46fc2718af7160e09bc14b8ad305fa11d420c8b4115ce086c24281ef15810a5e57b8b41052e138e0178b1486cf1de49fc8b48852f2c1c20c826f16ae2b9c17c821b090a2b046d9870306ce0a5a242c0910e42394223dc169169111d659687cd16ad11ce89b876b169110b631393fa884f03fc093c1270ce90b6621787c523f20b621d1d0f10976444a177c9430dc2499c177439987962ba2063c0c7078a48e21cacaff0f9a2c221b8c08f011a2aca1b7c7d11bb908fe11f87b486cb17d43f4411f887e1dec08f41ef835e07ba1acc33506b10d8e381826486b31f2c0378cbc869b1f2c627434b877e104c22f43358fa2028a152c415086e1e1212ec3bf280508fe0828eb482c305841ee8fce83eb086c17c836482af0be445e40db847e19aa051c0a30132036c0ab81ef040a4b7427685db1b661c0c31181f483f7353413e885083eb14e4047866b11aa226c743823083df10c431f81a3089a3a0c7a981711c8e45fc1ef907f00fa4b8a0abc20501b61f2c04c801b0b9a14e431193f10cd601bc469913717e63a0466040db840a026405187cb03de26e40ab83990b9a190c31180db04b9055e1cc85cd0c86188c19a881311aa055c33541ef8c460d3468f8bdf012239442ed8817102614e41ac889f11aa388433586370bfe47dc98e410984363baa06dc81311aa08aa023c30d08a210b40d28273008d028e051871b1b66036c0fd822f0421036e051808724da18dc9ea87630e3636cc06d87cb177237bc08384750909036e04c865f24da18dc2f6835727aa1d8c38d8db3085e06943118311089a11b43e580db1d8e109c152827307e2418c5bd83590729036e31185390c8619ac46a8813074604241b140a3a4da18dc38d8db30132197c1ab85ed010e036c0fa84e302663f5c05191e50f962ee42ea8dee81b749b431b80990cbe17b41ab871b1b66188c3e581ef01b62dac1ac8c5c81b71c6c6d981ef013204cc11681671fad035613c84e481270fcc19e4047808e474c38b80db01aa1cba023c30d04e6114421681a30bd60ae40498047081e0bac05d819e84bb39440d991e71a390426084848482ab4c4c0aa423f8a5637920aacf871005026600c84eb0041020e3e58b42803314e400c84eb09ee08fc00cc2050032026423d825d0f96023c32d84530c46020c6d9870309be3a1c44d88d50bb60dc2041c08309ba44ec055815484bb00640c484ec803308140c4847b01320c3c9c3836f0f9626e400c825d06960e660378b7a8697188c728834b1026386446a84ae86df11ec04c830f270e06243e58d1b171e26e4322839900323472041c2810c46020c1b7847280970f1c20c804a810719143238de88033196c0d2863701064c74388801888f713bc23d84eb0fa22b2227ac6bf0d8641ea23dc4ef09ea062457c808f09d62cbc21c830708f62d2a27bc7d1165d13d6277823f81321f3c8df823682c710c431f8e4704f245fc9f081a3089e23dc27291d3047e4e047bf80c502c602d2278c7cb180913be27584ee86df204c1b787f489df1f2c03787d1195513b63e587d11a0113ae8df809889cf04a476f44e5889e480a23bc63708ed138e3e587d1187111ce2398bb889bf1f446f444dd8fa22ee224fc0c7078648e2213c71b1d8107be0fd81ef16d50cd63da8e5119c9069e4018423034611240eb81a7270103763e58b088133037419a842703aa026224dc1ff1585109e06e849b0f96109a24dc20501b9109e0f98ad4855b1f2c6ae40dd81ba1f2c584806f1911037615686230f962d0c03780dc881b1f2c5e7435d8f9634521acc539011a0d2e0838399036617fc2fe8817102a227c45984e9093e1592156c7cb03120d6468a833506ba055c1a5407980f20ab4446434b84de0bf41c08c4f03aa2f3c8728427102a204c38188b311aa4c7483d866b0c6e1d8c2fe8e13069615921acc7cb066a0d640dd84dd081a2b540ea8ac2881b0cd43e583590376137c0ea849b081a315a26fc3350f9613741ac85db17ae103629c8645081913761ac82fd04de09ec2138703263a41ec31b8763169614e4728881311aa097433585fd102a22cc70c81071d110d660c48af9031214e42ed8381180a07545c789b906b213740788d1a89bb0bfc63a43598ff20d64409870303664c7431b8d1c877704c41dd8966893f1c0c24f44d39ca2024473144af8c8a19aa254c52b276d129e55984a582d22af2250c2351e21064e57981931589020e212865b089a06942a491e70c6e1f0c3e0861d0e22135404180850eda)) (q (ReplayFast.packedGroup 6 0x47a06ec34701ba0f9457d434781ba1f4469240dd81ba0d1a1f2cc2306b10d1e75087d108e107160e287d107ca0d1c22cc7cb1a610d1e1a3845886ab4dd41aa4473a31e4a62238caff066a350a1f2c1c507ca0376611835901b90f960e283b58fa211620e2c3e5038a1f4411783b4884f1ddc3bd8d7687cb07141f2840908ce09ec21344678f963392213c7cb1b2d10263e58ba087cb0f9420484231d0624044018171030e41fa204c1c508071f441da43e5838a1f441da8c2306b20f063e58b16876b1f2c6c241ef984607ba1aac08100450cc63bb8330838b07143e88347076a18940ff87cb0782062404392dd0b96242c9ec80211bde14e433588d311aa204c44d835487830ed4276827b04610ed61a382f304210e5e9108bb0838b07141b88397012e11347a94397883e24041ac43718fa210ac1b3c90106b208da0e2c7d106e23a848f387cb04f607fc1ac80990c4a066c32f8b4316aa2cbc5a88af9098e0d9c18882f515d217b446982ff1d3e07121b8cea10f960d645a543678b9a170c5a842d78f0e0034371877b05ad0d962e585d317b10cf60c0877b19e50c2e2548e5085eb14cc25742e3883218ac24283f314ad0b661e28f7285a312fc26183a2859329bc0e4424f9806093c60f42b18c56295a02ac16f00a9083e18b820e853318dc93642978c6e0b62149c4470eee232a08ac1151005059620c826f02c90a162b88384847f04140c28285047d096e6478317193508ce6b68dcb046a332a027c23304b61e1c0278dca850b0d94404425b8f0e4d7400640558ba201520dac435082a117c43f819b020a0c5c0da424f84362fc210ac403116e04720dac859102606d40d8833d068217e4149828505e9010e1e0804283db0f340f6420f877e458c1a541d787ca1cc20e7c431037900fe620803e834f38f48cc912c832705f490441658e560b220b1c21b193504de228870e8257105c233411d88364aaa089d09f253e100a067c6271d3501ae089811d0045010e1e58c8e806f00dc021806b0256033c093ce6d0cae46fc31881268257033c32b812b159a07940b18aba8257059409b91bf25d204aa0b2c0cf0cae058e31987db2236422c33b814180724ba472c838d27c21d14450846c819f03fc0678163159a07940a08aba82c703fc0b291bf25d204ac0b14165819e050609c84230fb64ba472c838d131e484410a86790e8207248d98f1c819f033c0a08abb03ca03fc5664141819e05045a140cf819e058c8df92e901fe04ae0b281e5025505962538ab480ff131c395807e82c703fc09b40cf8036033c0a0c1391a4e030c00d87db25d239649f082a72702069c150878708da1ddc3a2892c819f446c08187db01122d445a586271cb20e3438187631d7e033c8ae41379586079456a407f8c4e1ecc3bb8543224a1f22035c043006e01fc974806b165e2bb40a08137014a4bb4592808f0cae0ed43189089212219dc5938b2316520b8c0b484811e6a2bfc2d88ec8828301ac9098ac90cae2c9c058863321124c4c8bf88031b663dfc0b8867727c21d041b088a11eee2b7a035d2e9164a2bb40478b2f002e19343188b2702d22bfc0a08659026e114c4c990890cee029412481dd015617045918a89025e125c0358f3b11521f1c3f0859c82832cbc5928aed02d22bfc296801724262b240d1843122fe36cc9f3817101624f84908807d0eee05940a08fa91eaa1cdc09f8163163105060a08787072e271203fc04300fe00da09bc65925d2073a03fc1370f9a19640d281930c624ba403f41378f9a04da0e8c62722b907163258cd0832707f4561413783e22b52031c1f1165d010e23a8063089a2d048df8b0727ea010a08bd22110a6083a031c475006e19ec5a091bf035e2c1c021caf708f62d5a01bc29725d2010c14b91bf006e2bc4581826f05fa018c55d8b43022e21341f38b3c822f1074045884106160a6a031c139167a2b340318b42806f074401b8137022e2b1432c8e6d0c62109a08bc137032610943188e59038a2b1c73693e911d21d1408b41c59cb21c0c1b384a483273964381819306ce04ec5634193955e04ee97680fe826f071c32a813703263964381813b08e2204489b848e8277111c32a83710275064e32a81c7026e111c32a83711cb21c0c09d8471156a2b6440b841d09220c1442284d3053a09b40eb8afa827709bc05782fd22ae207c41188131082213c728829905a2093c558403783a204e401b812b958a2b1c0b48ace806f1f6c31984231c8e01f403b921127c204e482b911b03a2195409591a3026e00e421181a31b663dfc90f836101f600dc207413795d62bcc2968192806f0224204891d160a2bf4058877904b614b47ab8f4d1ebe00341828f63027604dc01b93270dca1d040e282b0881305a451d84610e8648f4571412b8fb6446c01c84230892455423583d102560ec66d9898f13b1074623981c707621f6c5a582590112102457c8b090a5a194c21982fd03a1123e582901b15f911ce1d8813915a910260e387db08462d2c12c808908d62c24296865305ee50321d8ce5915f22c24561870306cf107413782fd09a50bee18482fa80870a5c974804285f70ec422f4043852e010c1b382fa8803100413c8e4686cf0d9c1cacadf00e62c8a1b3c3670f9a18c40478307072a0c1c20a837515aa10e41cc845f10fa44dc2438b4a872b) (ReplayFast.packedGroup 6 0x1d8c6d986370fa208e2001c1f5000502669e187cf260500a611581088007020c010808f0c46026418280031b661c0c108829c8007020c04c83050436008404786230a720a0419680a502124a64024825d102e20541fc884510b608ac2e082310052000c78342318c4608ac330849b012302440ba4003853a1c0c10d8281065a18dc01487bd00061d8c1d3833e84574a6440988d505ea05d20fac0830132020ca0281092532205442d8817108a022c214876304360c1419f83bd00e60f92041d1bf01060ed43e881f5010e190c04193d50e3649b448587631b66187c31b82310486170c26c8baf0456234c452839684872ecc6ed8207102222949108de284731f2c118cbb909b237ba116c3a909b507d604183b5010613b420c82fd04de07d4a028db300421c0c311808f05360846423887b1d7e05d20fac08309da042413d817589be1f3c118410984221f3c26e40998fa21272041c08301324ac40d793d5010e1d8c1fa84d9045902666118083055a14e404c832d0212073c6d9842505f20c1410d8a4102e90426041809918460ab424980a5084a0cb49cb810905f102663e58cda8007000c784874704d63c32041cc2301064ac493e81af27aa187c3b180870c86062411780990a7207d41038365070208820fac811102644dc46a846f27a219aa04cc40d09b21f2c709409785fe0bf45f1408398460d6404b81f5013207bc04181950a72188c0dd8fad070107d604b8db30e2a3dfc31f81a3084a0cb49cb8c230ffe4f9c8bf8171099a1dc496c807d048601d40fa809f0e6e1c020fac44d22fe022417b804d08c2093425480af09063d5c7ae8f591ece14ec33e409798460d6411c80970836020c103808d0f96205c57481f515f1020e1ac80828473308c0528425065a4e5c17682cf201208e419e84af09520bfc783423988de08e440f82ff05fa204c181820718d90b3e6118425065a4e5c17680a505ee08e427c8e530f0e017c00682cf05bb0fac16f42cf85ee189416e8539011a0bc477b8eed059e1cfc77f42dd8c4a0d7420d819b04de439404588111c663bac888821b192908e623782dd10420c0c20688670a72188c0dd838116fe1e5411c44f9814a0cf42578eea85db0f548e6922705ee0bb416e840d037613de3e58b8e85db029419e84af09520f1478442dd85da0b72178d12b05e113d621f84ef883611f2275c5cb070113967c787451f5108e61d5823889c7104c1de93ba89b7104c8c841bfa4763b140df430ba5b24952181c7cb16f50be63e58c88836f12bc05482f909e102a63e58c2a812310743118091036e205c44f881b033602a2024c3030092086c1f7825c81530c2c0548e2a86571064195430b8c4a0c2a26cc5c3122d134e42c8962847f0f1c11f44cf8f963082257c7cb180a086c5f944a98f962fca17cc2f9046a417211bc7d1046d129e3bb877b1b5912763e58caa89371f2c6f744918f66448a242c481039102d605a8b8e8153154c05440418c6e1604020857c832306448984183862e060a0d4c3d30351097620e848483f307e412e427da7c609f2168c5c105a100662c48018805b0694016448f81ba34ba08fc32d023d028e19680a286b305bc1ac4337882e0cda245c42f26dd067e186819e88f7086c6404475a37e03720cbcc2309ea122a00ac015032d11ce1e2821b060a0cfa195c26f05f2053a049c093052905f645984d910ed053e18b83ab0fed02d65d0821b16f5003e2f185490cb6053c2db92650dca06947d884cf016a18d40be85010e4e0ff40074183875644e207ec18308a60694401863f01fa10c40888e4704f20caa22cd1891c82339220fc7cd171d0fae3bb877b1755085618b83af04290f963e58dd686e3081424d436f8e8a36ca1b3c309060e31ba1abc309060e2db219ec49d169a2ff219ac7cb18b906a6190815100d603560d480d4847b113c11e82be85571ddc64e425588e611e2111c4b12211087e229825503b1036e19680db08561f448df836683d31ddc19e411f81ba071406d82050cd2199c33283810329036e05180dd038a0dc406d819523ce308c20f81e9055616241ab864308de047c40e41e98f9614e45a1411f8b120d5c2fa8623023e2c720cac7cb15a9052620e84d280cb05ac03240db87ca0dc2051c1c50032028c10f82f30291028e0438019014603740e280db05e6308c9f8819522ae207c40981e925321f2c68f41e9971606ec5e541958f96318206dc019014603740e28c2301b60d640f481bb15e9006611180dd038a00648f387cb0312188c0dd8d1d0a72174c1c040198f96135c00c82f303120652111c22303e60cd411180a301ba308c0c482f305bb10343e5864905ba345219ac0a318460262130c2fd2465088e05181c504c10656602822316d5005600a819484c3308c1a6422384f6315a0f4c33515a1036e1ac8b3e81471f441b7862304463a8406e81c5186a192405182f323ce2ed49e181e904c244dc46980da8147028c595436f84463a841b7422384463a8406e8021031206ec27642238fa2071422a40dd88b203740e283b504460bcc0f981ff16b5088e238822323ce174c116c7cb1acd088e17991e718460ab41f586490f962e6c29c866b11aa204c7288cdb045a021c69f843f027e088c48d85391ab111c63e58c1687d718943108b96868f204c27084db036e0fac42a411f827e)))) (q (q (q (ReplayFast.packedGroup 6 0xc0405781f101862cc47ad407f960230646c280af0eee01fc66e82fd04de077c6be407f96024c246bf8c190886193c0ce912f1af601fc6be4087800a021c179848e810f000c002808701ce16241bb802905e6000c6cf864d1b2a02cc06e40e780064a5c8a580ab0c1219048a98d9f1b2a1ddc22280dd8e561f24482884f0fc60984910939919c5021e00280dd010e0bcc07340dd800a4c7c06e82f3012b000c96a40878006021c3ff82f31b31021e06e82f3000635d460f928f010e1dec0eb809481cf000c6ba8099183d037600182f31b05021e0018e1c805f000c017407b87fa470a002c00501ba000c04380051ada1f3403d4087810e001406ec32d00af18cc32c81a3261245fc98992e900ae3dfc9858db281b7039c0624087810e001422b8301065a162431f8431261245fca02926d1efe470c908839325b24a5c39980ad234a00a418983a0810f001403dc003065a068c31f8431261245fca02926d27ce3dfc6d9808900fa4b6438180c500ea11340438de680ef000c03b402980064bba002c0db00520014974807b03e21f3460b407b8186115c3e6825904fa01ea06dc029000a033e001831c812b0c0421b81f11fe23ae2014c029000a5014974930922fe36cc04487030602030c22b87cd04b201ec0f88c4f18ae301462e84c70a5a033c7d9407b86263d6a014c005000600a49219405180631347bf8db3011e1d8c3818fb3108622cc03d40918c4e3afa03dc0032612200c03d8c5a80530c0421b841303e23ae489b887d24ed001604880050ffe108c19685890c7e308c8bf880326264acc0d78089020604446d984cd0452470c908870302da00a406d8c0917ca02545fa40db8b121e1c06d80dd027e1df405a8fdf016211ea06ecd391a6a34dc051c0b10145036e25580b51999025e0018c8719b234f404ac305253900a64018423099a45fc6d98c23035e4844088858902da1c0c08180890ffe025404b8029083209bc14d883f1086212c45983e7188e10b4628402997fe2fdc0148be2812b108c26685890f0e200c7bf80fb034645fc6d982a7081e10cc381863f184606bc8e1810301121ffc0ce80af016a025420c82fd04de0a6c41f8843109622cc1f38db9085a36fa05ac13f0efa3d5204ac64d19d233ac03f8cec80ef058c6784005a80a0244984917f10064acc0448103000a4ba40b88f7f1b6601dc6178c0b17f205a461840778e061ecc16d8095065a162496c85df00ed02566a18d471a8a150c313852d129501de03b8dd919ee1ddc17e826f03bd01de03b8cfb02d2378a03bc19d0c9a1ecc2a186270b2233e43bb93fb05fa3e740be84e4800b000c401810322fe022431f864d0f66294461b8ddf1a9637b40ce8447015e150c3138f7f1b664f9c93687630e0601dc67f841905fa09bc891829b06360c6441f8843226e212c43988b303a609842648569027a1ca400240918122308c0018091086237d404a878a813302bc0d340918122108c26687ff1b6645fc40192b30e06022408181af02e2026405a8dc718ba359c18b83af261902d604c8259015230146158bf3264a305a054c0a3034e36f2051c5430a5a189c4a58e4b090a38fa04cccc11a36358c9928dc2812336cc38192431bd24c248bf80891bde3784680852d098e189c20c84e91d3207ea043c0031bbe352c6f68cff0a5a131c313841905fa09bc74e407b8206074201fc0031bcd00a63958182804308441eb92d0803346dc3a6400380321f440014019807e3a841ac801905e608da001c03f000601ec0148019004213b2014d3d50e3600b4186834e8043008400c8109042600fc8f3849b1d424ef4014866106d21ecc048407b8fa201ea001c7d10006071403dc07b0032115203dc07b0a72008600c800308063a84010407b807e3a848f3801900060084311807b09da06249ea871b24da4dec04c87691b66183c1c0822501b901ee03d803f03e60bcc06d407b8032042494c8811226e01ec243817480f70064084803f1d42008404781f30502029471991e7046100fe00c800308050066611803f00f6479c0018585038a094408f82f30146190c06e801927a20d3429c8221033607fc12a847911aa13c404693d50e360c443b18ec7015212a41f8833505fe08d42a189a1068e426203dc03f0006133c8df81c4807f308c01f91e70b0a047c1798bc900060374051829f09d500fe611835900060f046118003007e46fc93680870b96037430f83810a721f2c6c9403f83e610946118003007e01ec3ff8f7f237e133493a80dd001a06ec131407b807e000c2049299102244dc2378474807f119c001c0b5007e07d401f80b5000619a4196820903e618fc2188f7f1b664f9c984917f24da4b641c9807b09da02b422a80fd24124a5c1da801702ea0bf425380b309c900fe05a800303e6081401f81ef032900fe00180b5084613340e081f31a4e068c196863f1efe36cc9f3917f035e00fc35e92d90ee20a9c00892c500ea113423884a9015212bc0db82350756118482f40b58006084c001832d016a08440ff84f684234fd41888407091502d600191bf04220d640ff80b506e22aec2528ab4816b000c1088425099a07fc0f98281014a0cb4206808f0f9610945b58e5317be1e1c1f59397016a3c3a108c0031846084a0fad40506b208da041cccf19ed000e041800309da021c9ea871b24da) (ReplayFast.packedGroup 6 0xfac115808b091e394c11482a704360dac3bd842518464e5c05291b4816f07dc08292ff016d028e153806f0781027e249808b1729025e4dc808b179d022629e875280b707ac5f940398846308c02d80390ffe0ec493483de80b7200c61184230c7e1f04374805b0f861c440e7818f03464c4c8bf93e123720f7c45084490712462c02687450235016e211863f0f861c443e087031846073c0c781a303820f548bf880302e203ec044921123724b64081840f04821184399805b04ae0a9c127829f02d208da02dc05b0146025c068809e8073108c31f87c122361e2c01c93e12702228401186750cae006a0c7c1d50036008c0f740b7862e04149ac40a384260d3c05b848e80d71f341c2404380d6010c035845b005d01ae1fc83a7068e028c148802f07720e4403582f3099501ae1908137029a4a5c0ad80b900d6063a1fcc16f07f1115614881fd04a111162af84310df245fa21bc16f03564d2a001c00324c510b6001867284b7000c12d4233800608ca01bc003006d013e001804e8297000c0a5442780064a3a206c00327411026001938a8807000c9a0432580060c921fec0031ee10fe600191ac87eb000c8ed43f180062bda1f5c00319b10f960018c148783000c58343bd800638321dac0030fa50ebe0018d3c8747000c5d443a1800635d21cbc0031b750e4e0018db48723000c6d543858006372a1c1c0031c210e060018dc486ef000c6f64373800635921b8c0031c450da60018c4286cb000c5b4435d800631321acc00318510d3e0018c1e869b000c61b434780062cb219fc0031bbd0cf60018dd4866b000c671433380063642193c00316290c760018d828637000c6cf431980062c7a181c00316ad0be60018ac085eb000c59c42ed800633c216fc00318050b6e0018d1885ab000c68942d1800633fa167c00315cd0b260018cc6855b000c64742a78006321a14fc00318e50a760018bf08537000c64d4291800632a213ec003171909ee0018bb684f3000c5f0426b80062f0a131c003179909860018b9e84bb000c5ed42578006332a12ac003198509460018b78849f000c65d4245800632d2121c00317a908e60018dc0846f000c65f42318006356a115c003173108a60018d68844b000c6a5422180063152109c0031b2908460018df48413000c70b4205800635b20ffc0031a4107ee0018e0883eb000c6ff41f3800637ea0efc0031a15075e32b85e52111074e20e837283a30794872417b817205ea0e2c1c5177614c45e341c58a6e14b45de41bf96d607f461c41bb8c66454c01541b7904a195416a41b383c606ca0cac19516da023c5ba419581164d420c4c0031a9607f45cc418780062ea40fe8daa8307000c9d3417d80062f840fe8df482eb000c63181e517c105b606180cc82c7000c9cd41418a1e3fda09ec71908520e14170930e80f7008c00d920900f645d208dc11b027904fe31981398046011693f801a8057008c00d802b008a095c9848f7f25b21bc2022d2430046006c31f8431100645fc9848045031a061c7bf92d9072604e209ec0030392273465a4045a4863dfc98492d9008a45fca0292112362028c53780b4827302b4a0285bb242246c208fc00323d1046e168811b074612e487b411b89824f6a088c0031b061d946f640e1a156038478c4109800633fc9d18d8281fb000c3ba40e78006093a06ec003271d036e0019178816b000c0548dd48087000c02140a980061f3470440a38006010c6c183c5195102660768382810f3e0485580d9202101fe0018f711a9636ac6f38df5052232a2015c5e50cae422a011c2f3000a349ca028099000a00ac03f858906ea008c073878703e2021a04cc07f013233746bd808f000a00ac1ba9309256605c460c8d7f1b6635f438180a281334ba40154087884e003203fc0051a4e00ac31980db0b1202643c3807f07b600ac3198005061a06fc2c4837522fe3dfc6d99405009a4b647e08745242204248cf80fd1926325c64a8529056501fe015858901321e1c0028375100645fc7bf8db3280a4ba40818111011201fc3b192d90e063f040b892110c8205b48cf80870eee1f3400680a9186203743368999039102a63bb800d015202d409f80d71fcd02a66d28da70146368a043c5890f0e046c209808718ba30ac6028c57189e150c3bd801f060e189c26387e71d4e3aac3034087810e370c6e380b10151046e61c8dad1bde37a405881a682130ebc3bd90d521c2003425e81c881fb0f14164923c81b7046c2f3888b0cf219d4308857f064e48fa04cc0050056008e2278633034610c4984880326263dfc6d981110d7a1dc419491d304e609e42008023072241840a84087862e0ebc43189a68057001401584310b1207048bf865d00ff18fc0d18f7f1b664b6419980da805700ac07e4005810e2c04002805701321ffc6968139180e4c84691807f034d026600280871602015c69287cd1a6101fe0588d2a80af16240438057000a4c7c3c38b0102721ffc03f8777001a446c3ed86331cb20e341c992d9013250140b892110e66091406e81410e8a3be42e78f7c81bb24b40064099835e015a03fcc211b3602646bb4057810e01fc580805680ff021c58080050b1201fc06e930922fe3dfc6d9808925b21c0c2ef80e703e23ae440f88411f6600343bb8ce481bb021c580800501ba039e3e68c2081bb)) (q (ReplayFast.packedGroup 6 0x3e61a48201067e086415840a182de401401780f901420c5c08f82d104f610640cd808b020a0a0c1084155a486036a051c7cd03fd028618e830706690156012816100aa1c6c6d9816f200a00bc19283dd0142034c80840a1805e02ac18680a30166084c02782210cb6076c11c823725fa395202ac02502c20154050816f064a401417b812580e209ac19e814b072606d40ef40a180aa0bdc7bf8763014202ac0b788032626010c0aa8125005e048c101837704220e443bc85d9035a03dc01f80b3044906b63c391d921bd0556021880302de0f740aa801700521e1c8ec85d121bd0556989865b035a05540ed40a185be0d341ac921907ea1054401802f0206083c1a7405582de015416f834d06b248641d98307005e459202ac16f01420154802804e80ab015402740f987220c1c1764055802e080c06b880304220e4416881030efa015418e83ad062e11fc20c886509a63dfa02ac16f02461e1c02a85ed2191036e08f80da814302ac0b780a101fa03e4802802f008645920e5c0a51dde05161ff846105a903e60b780ab0142196c401931303b603e40d680c927020514017820304220b4401f833f02d20892050c65b096d00960b081cb005e05840e58205035e4f5493e87630c3e00941178365069e46140534025840a06bc188846d074e49f430f92b127aa1d8c61182bd237e1c6c0b081cb08ae0d641cb83a107460e041d7844d040e0234082841b063e204440b8815062a22943fd889f10b64dfc1a2827504320aec0508239004a03c49108ebf05fe0e1c1da88c5105d08160b0820504f208cc1ac818f074509e616f818f03dd08ce0b08205051e308c13c8232851f0d3c0c7826084f31184047818f06b908ce1028161184608cc0c7844d014a09e413782c084f3063c20c83ad062e05bc147870320f64c743b186370252000c71683411c5e09e442b428f889a10641478265058303ec8c5428f9846063c1318419062e20fc423887b04863afc2fc85fb04f3043422082788467308c8df8232840b0814037829a840b06ac0b081cb1846081419a82d5040e0ffc3158817102a227c42d80a70ec641ec3818ebf05b508160b081cb040a01bc1564205883a308c0d58461014a10940b78317075a04140d8881510b60d043b187c10c6e139a0e5c1cb02de0814212885d184607dc119818f07d6098411581ef014a098c047813700be0fe2119c2df06ca0d3c1ac835d07ca09bc17e808f083236cc7bf8803062e0eb4381876302064c120e5c16f040a07dc0e54205835e08bc33d41cb884a21740e583651efe4f9c40182a100220d842368241026e013483241cb884a2174611818f045607bc13c826302d2090a0b0c16103d6072c8df802f184608141478779091e4fe41094205872e0ebc16088230fc6488411c41cb83d646fc19c802f08120e14102831b0466072c18b83ad06f90ce6098838482c30d0c098816f038e486c017804302de05841ee925106e20ce421693e7100600448d1433982de06ac082833886e3025418e436b84f211641b84205815e08121a1c3850f9a0e42141c441016e1ecc14181b085cf102c1734217863a042c16880db0212022c049909f102e2054422885b042e0d0a0f4c36b04221df403f418183d20602238d1af236111be099813518490fde34383f688cf452c1c880db04221de42338f8900fd119e00b87870b8e3ca47a48f2d0626114c9914049808600ac0248183055a0c7413093c508760c6a024c02b008606e4024842c88c71f340be4049860e07f40248e4f0876095a0dcc29100e60cf2049c419012606e2230c08f0116098a04bc281012d116e14083ff01162eea221c5d91c09107e86884ad21ad0ffe046808f03dd0fe69cb823504363c121f5c3a303ee0c621e2c2f300550f0613c837904110e9618e827b07220b941bb422384460e8a118c33f046249141cb438ba2ce136a111c379072d06661c584c1097e088a030c061074a0664456438b8ab6130c259910083cf0f8c0f34323879a0c8a0f3c49f03cd0e267ee88dc85670e2426082b285571dec1554389856612e425890ea86e718349664331878e4ea217dc41707150b8e21a82fa854f041c0f6427d8c622582129c331094e37ca0a1d3c7028508a668682531a1107be13e822903de42345ac4229971e07bc5ac827d054e2acc72685e504520dca0f7c1ef05c50dce3e68b8083df07bc1538ab283df09f40f782291716179c33c8b830a4e14f45c38b850162131c748932116fd07be13e909103dd0b8e20f8b80854f01bc5b6422984fa07bc07f8b5883df46fc5be844304fa2e240f78ab3170639646119321171e1c0c5c28b7f170e195431384810ef21cac29492e122661f220f7c1eb18462e145be81c7171202bc0618b83032e12047af41d58896462a07dc30f01f5070616f81e504f9058e07381e504fa086c130413784a2063c14e411b84a2079414e4093902e2054422885b012503ee18880fb0846028c6aa80fb0846028c26683af0ffe0c441f582a7091e06f410d83ab0236081424783af06e61d943bc907724ea41e208dc0fb062200e207dc31107d60a9c17b822b01f60f040fb83cf005e123c10d82e3184608c207dc0fb005e4c6c226816281f70c441f5822b01160a9c247821b078a03ec0b1939308c6308c9cb80a51dd503ee07d83af099a0f541ff813681f7) (ReplayFast.packedGroup 6 0x4ba47008d0d08fa121c1838dfd226e3a8443e92771b1d02860fe8dd6812b381c0118b3b0142025401340a18392080c0c78dd6812b02546eb931f167601bc65b409583f6381c21881cd188a02540118b3a812b3a940f64077a4921a3c346807680ff3b7c0b98edc80ef46cc0088013017901ae03583c907860c72035c291077e0ab202fcc3d181a30ec622816917f5015622d933880a301445af81c904d618c45388bad071a10945e2805506764c842248ab908d22dcc02f8bc10eee0a4c0068bbf16420e3c95890a71399017e5388bad04d60154224918b0c624c743a292fa80ab01445af826b14e22eb45e284470caa1ecc318931d033a072402480270ef2195c0eb92fb2122003433a8ab902ee2efc2d885a30b82477c09883bb1fa2395c30e88270aae1574262860680a309ac0268a71175901261c992e9009236846db8ce7237e308c6998daf02d236c2026c12701fd01263e68db6805310d421d8db6804f1e1c00682690eee1dec6db402588420c448e6800280431c6c1398296801f03ec76340038006003c01b8ea1006e308c1a38021060e242c1f84021806e0084a0282f8804300dc611834706320c9c1d48317082610d438c819b03fa117c43f83dd205639943f9801f07e2022c1439392803f242c01b400f801e00a4010800f004e00a49218025003e0bdc1fe803b84e6122a012c025063a105c13040258826106c13d401f801e009c01492430092007c1cb833f004a098c199843502560a641c1401f801e009c01492430092007c1d0831d030609841bc916705c5007e0078029004e490c024803b061a0144026822b046a007c0be81170485007e13d830d003d01461c8818704460ebc409887f09c50136921804d03fa062411a803f022e0842026c08d118e205c40987fb10fe0b8c11280f1007d012621382ad0536093c22a825105220e2c463403b801e009c213802924861c6c01d82bb04ee0124814880107b642b485484e1046100ee21382a30076080412083db13b900ee217803b0d8101261ed8f188053009c0148049009a00ac21380db0142017c052814500a22aac3ef92012709014616882ed05aa07bc21a837903fa15da026c029004e014416a8335009a07bc176842520120b7c21f84ef05b501460138029009a05140528425272e01241828f072012058c0e540498052009c14f824f00920134128842505360ab4804829d087e13bc11b404d9a4e00e42364029804e0bdc01482ad053e096c14d824f0832023c02480fb04de10f402681ab1b6604dc381819d0922095a026c29f04de093c20c829b04a2066c0268e530592095c0b28236809b094421e811b053a20c44634029804e00a40268051084e0f6c02a405f8666012419a4051804e00a40268145014a109418780fb272e3bac02880771dd9014602f931900a2039a026c02b039e013418793e700720044120824c8053009c014863f005623cc0e7804d237e484401c824120c900a601380a5028a00a40128049012a0b42014c2f7084a46fc07d939700d6489c729805f0a1600a478b8f0f00ef08d403b83a080d7070420681631c6a01ac1b283a306560982035c26f03ca10741ac834f052a444441f4027805e0bcc0138021237e4c6c1eb846d014a051422680fb02ea046c03581e506b208d41dc8f13226a099a035c365074602bc11a83b91d9e4c647894027805e0bcc0c384cb08aa009c38d817d0ef201fc05183fd00d5028e139920f043d01fe0be818705ee0c34035c18900fe08d40fe91410485009e01782f3004a061c06d80a5028a009c00b817d0efa01ac3c3802f05e6010c0be84cb0856479c3e680a3007e119c29686091e8a1d143e1406b8f0e3ca2013c0db08aa132c0c38f892412062418993190941003e61183c51216308c00784cb005e109c1ed802701ba04240a04027801e308c265802f0142036c1fa842708be21f489b83db08523fbc035802722f60dc2013c29d090e08da007cea11846003c06780b70056242c201842701b6028422f887f10261f341b5400f819e02dc6118ea1084e00ac38c800f07b6100c0148787004e3ac4757890b01b60284287845f20f221f403580b5050e0434039825a819f02dc6118ea1084e00ac1c880dd07b6033a06ecc23074902de6118ea10056118c7508c2307b600ac0c38427016e033e007801700521e1c0f483490212143c83c40b78056060c13d841b01460444314890b042d028e12e81fd06ed028606e827b08360c7204ac1fd03dd01ae05182d080ab02940a28ef0804b0cfc0fe8262803f01ac00f8301019d007e11687cd10fe204c1e04003804a0154001863f24da007c04a83bf040600bc0b783dd280a05c47ae4095840600bc1b84003814200940b79005005e000c05b809502de401405b83bf024902de0b79005005e0e44168827b063a10640458109016d000e001801f80de0a42001c16f200a00bc04a816f200a00bc1df80f9061a0b141a5887f102621649ea926d12161d8c31b82230006007a07cc16f22c90286012816102de0bdc0aa9005014203e41848301035a047c14d41ad805e0ab208fc4350e3610bc0d68219023e09420d6c317086a1c6c2178201057206b411540f98e3610bc0b79005005e0e441a6827b063a0eb418b80f9044a10f408f8219057206b613693731422029a08fc317075a106c3fe90af016d))) (q (q (ReplayFast.packedGroup 6 0x135c75084291af21d8c172827f01960f1c02486030a8e04741a2876d07e6087473f8067015601e200ec00500a200040148dd10c52439440b889f01160a0419e86311b9a029475f87030f8610ac00e8d7880ab00a4000908d0679009e0008029038e009c40f80331b9d009e00080291ba200140288629067a204c0e880bc80030014028808d0002009c000804d0391009e0fb82f48003023c026808f25d20014028800100fe023c72c870300aa02140138cdf1846081c6814085883a022c87282650be64ffc41f4055811e009c000808d000a014402a80a103a602144858d072312337a02ac055004e01fc0028051184602140828d8f016a361a042c001000a014407281d31a9e44846814061820a0cc202ac08d0061009e013807f0002023402a800500a200dc59a890b1c822bba02ac001000a014403081b31846023c00292e900a901860478001000a01446118df91ca24ba4683402786760184013407f811a2b2c000808f000a014403f8c1b23ce30fc1cf92e917f501fe0468acb0002001402887b50c56308c61d4001811e0004026808d23fe2b2a000c08f071a1d8c40a88b3102244dc046800500a200048f380851676381422181070c5215942fe91df00fd02160008811226e023419d8049266600c661180368003023c72c838d0d7a000440a879b102244dc0468005161e363c12393331b1601246118d87191a02d41e792d9014204a43b883290eba00c203fc33b00910186848808e8003024440a879b00020cb404680050252023c0508e59071a10949748c230c621c5438892d90ee200dc05683290eba0f1c01885ef00aa029477287951dc500c604784251cb21c543188711015a0234611803725d2112401885c100fd00c632b85b524ce01848d8400181221124047800500a2106c40a885b0f36204489b808d0c5a39641c6842525d2308c38187110ec600dc1e3810506820d1418a813b015200c432b90190a921d14000840f0c3a021426a4031800a014404a8031043608a45fd403198d632b40188be8815302346118037011e4ba41c685c10aea01fe0c2812f011a308c01b800500aa029403f40918092023c40a885b011a00140288c23006e0834053408f811a0bd40378244811b012c0eb9321011a0724013408d81fe012a02fc6d927621bc2025c425006b13340014005a80a0012019c02903923b846164005805200140e4818f1b9e00cc01a8d408067001401981c8806b00140e4818f005200d46eb805f1b99001601a8029000a37340258dcf1bae00a46a0805f82d202f2025c005006a00a405b8029000a373c01a8dd71b9a18cc0478033185a3b8440f889b08621f0c05a870301223742019c3750069001601a842310ba00cc319836f076219e497d801b000a17ba019c18f0846217401981af00bd00ce211803508d6112402484332236040c319804b00664244013404b812a380493f90910ca600dc22183ba806b00a419e804b01f600d2025c029067a063c1b481c903e6052c057804b05ee0c4412281df0436023c20c826f052a20fc89b861703f5012e014833d006b063c0e4803503be18fc0254035805206bc19e40339efe10c4235846d08920a840249275006900a601984570152023402881bb006e0f3401487cd01ba355c6fe80f91a1a105404782a5110221141b18db2811b042405492e906f2205c3fd808d00521f3406e8d5727c603c470041098f9a37f2014c7cd006637f401484390212037408685271c020c1c0478ea2821b1f34054863125f60252019c0a90f9a18c4019809480531f340548095188a114c8ba8b3b02120c1c06e863106ea01441e680291b1e10ac3e18703021a3a846fe410d9c9e0fbc0a4402981160c1c3e68095082a0374054810505f60cdc0d880291c0a205c3b68fdd0ff631f2084c0a925d21f3468640f9a5d202a207ac71d0111039e912802681bb03740fe805081bb115c05481bb04061f3459d40b5816a071c0e49091004e135c05a80cf264200dc018806f25d231aa067c0b5006202f63e680b7a5d233d205ac0310532077a018c655038e072405a881f00621f348ab833d01f618dc025c42502960cb41408245214e4c42018c7cd0062135c0e381c900a2394440a885b083a02d440f8447009600dc05b932103ae009a05bc47d1b9d012e8f38051038e07241239091002e362c1c681050ec6012c6594031816a207c26b8030816b0a040e381c91026394402880b5038e072426b817103ea14fc33f91aa816b071c0e488131ca2014405a9091004e0ec486540b5838e07244098e5100a2048c3e68859108235e40478f7f0ec6028e2398c9e806310c40e381c9241604bc31c81a3261200dc12393330036012432b854900621e0407a40a18206446c0a340959c0e028459d809500a202d46eb80a3016e105c05e8923036237f4485808b1a1902f60678d8f016e07ec05e8c450ba220543cd81f9044e04bc34b8048819f02dc0fd8631082e10ac8f387c11c0a1d8c314933d056902de0828107016d02f60f682a7020a02de70291e71b1d02d604a80511c0e028459d85d1014607ec05b8d8f020a106c1e380b5188a04cc9d4849907da202c42c8963071902de051833b004d028e0508b3b012a07dc02840a1814202d40e480a2816b03fc0fd40a3a642009a050c09500a207ec6eb84170142009c9128c450872) (ReplayFast.packedGroup 6 0x1d7403a83290cda020404a40b3a5d23192048c0251006132a02dc0e701e100b602d8de2804b02e40488025244a196401685e52646113405940b9a11a0092048c02505ee11b404885e5230502ce074878705ae0034180825281270b5c00682ff055500960168093004a0ff2049c02d05ee03f4226918a805b46fc016845322ea024691280e9009f005c3c3800d04a60c24155402d9f1203a40279297017602e48df80db0e36067c016408d811a40e40569040811b02dc06e903280c3094c0fe82dc80b700746ec4057800e2372025d117015e4432022c1e300c100d60398033059d0016611800500960412002c04d00e60c4402b8005061e024406183ff014a011476a8747006a3b62022c3ff01d603fc2968b7719822fb4637862b076e4fca01ac0330a7e02ac05b80dd006e3b5c7698ed10bce17941544005806a01140178311061e00140014045827e041201ac18f061e016c01a80fb027e2c140f58c10806b108c022808d006a00da046c04500b6063c0f58220808b016c0c78045006e07ac0378bec80b7063c02b8311011a024c059803703d62f8c0b4805a81670c44022829f02d2095a049c18f061e03ec5f281eb027e00da046c09301f604fc0464093884601bc01b80450069015e02b8104811b01bc01b405780ae0ef4188805705aa003c1998419049e086c046826f061e0bdc0598093031e108c0de80c306ba390c7ab814f072e0f5416c4093811a0c4402b82d5001e0ccc20c824f043609bc17b814502ae20fc42583e70411015e0468311061e0114052807316ea065465c80b3009a030c5338bea808b18cc02b8044811b0c3c07d8c7f011a2e54319806f027200c2046c1ab011a041c01b408d861e0c44669808b035603ec63f82f7011a079460792251c9a113469a8d59263618a4694821b02160eac049410783ee0234082c033006d03fe63f852d19010236188830f011a029407d82f701fe3bc41eb83d500e62dbc63f8c7918ee18ac06782e505e2320c726809081ff1eac3cb87a11df600349238f0081cf0794073409983fa026207cc09903e22d82078cbb303e22d92073c1fd186503963e6825681c30fdc2d940018976000206ec4bd000101ce0398000819f14dc00040cb89720002060c4bf000102f62e78000816f12d400040b589660002057c4b1000102b625680008157130c00040a989820002053c6fd0285028e0bd899280af0b0c02b40a184fa003a04fd31d002d026661781e5175d025e01b85e702a502561bf861c812302441ce8be4812302bc0588c80811f14c4000407f87fe01fa046c09f07fe334a043c0e90e01021604c808680cf019c070407f812e3452020c041000101f697b800080f3125c000407188a646bc23882ef0946057200cc839003101563c3805504a60c1c0c0405180a2000a033c0ed01be3caa02ac0ed21b90146028865911a1014629e8002809301241e783cb07722c62024c32315b9010620f84b90962433a01cc199000100ce038800080530acc00040279e3a0002007c003004e00bc007833b2435003e1908027005e10ac01482c301aa00cc0ad8115001e4012019c1a5005220d4215899d004e00bc1e890050c7e200c72f8400805311440d28321004e00bc01483d1200a200c1ad8444805300bc0138029262600ca014c42b133a1144013802f005244ec0ec8609024201f40e1803386764012014d36506a9009e215802700060f4c228899d252e0534040936505ce0302013c003005e0bcc19d84ca803b12040004005889200e49374001805200046eb8029000200146bc91e7003900160148001067a007400280510082009c2e085e70bc22c8c6e9864d0eee08fc09781350266012434b8c2c804f0004014833d006619646e78651004e1d8c0148001067a007431687b3000a01440cd8e450ce21ef46e68ab70a4e1c0c7a5862b098e0db2019c0010052373c0008029000a01440138763003a30b40678dcd111e33d4045804108360cf4019881f102606c4081823b0c223912020c0050052000419e80410039009e0148001067a0074002802700830724726852e804f0004014833d003a18b401381a50cb201542f085490c3a01046bc806703262c8a020c5490bc21dbc21591f9073613cc0204067803a009c02a802900020cf42f08067009200140288105014e217c3f281d30179019e0af876d04160b346a940558052000419e80270cb20074316800500a2374c326877700aa019c59185d123ce19c46bc841b020a0f1c11f812f026a012422881e1015602f404581d30a7a205c40a8dcd1b9e1fec44f885b0c563afc16986e680cf00a400080e70679015600080291ba600a4000833d003a179c59185c10eee19340138659000a01448f38d79047e04bc09a85090091009e0148001003a30b40678dcd000a014448591e719ea35e46e7808b0066207c4208859014500760008029067a18c400e80271a0a30b200ec01d0bde0004014801d1ba6009c616800500a2374419e9225009208546bc80010052374400e8dd30a86193419e8027185a196400280510c521ecc0cd86310856240433b87c31b9e373455b85270e06119200ec02900020cf43188005003a49fc297401d8052000419e8027185a374405e80550b8217945918067003a373a033c00500a2041c31490e5102a22cc42d8811011610740148001146e)) (q (ReplayFast.packedGroup 6 0x16ac8fd410b87c60afc1f0408b81160432084ce0f003a3862035d26700d5022e05a808a81e7042c06e80ab206d038e38c828508510186011806101c6042206fc1a501be077402e894308a61224079410da18a02dc85f4093a23a02dc8854001812642e400090c48217413c000903880b30164060810a82131ddc084410b80b202bc06590e8821306fc0f881e5177103f606d80d501e901ee35c80fc800701ec001406780ce000a083d197000504068b98002812f025c001405380a6000a026c04d000503fe97d800281fb0e2400140fb86e6000a044c089000503e612f800281eb422400140f1a236000a076d3e9000503ae1c6800281d3393400140e791d2000a072d3610005038e912800281bf23fc00140db8cae000a06cc66d0005035e2f3800281ab179400140d38c5a000a068c6590005031629e8002817719dc00140b38ce2000a051c66f000502863198002813b18c4001409b8c5e000a04cc6790005024e05580dd216d01a603480dd01964462034d0fb015243d201ad2e90005006600c8035016a42ca01ac0010031000e0348005000600d2045c0ab2181021e06c8f54810707ac4b34081813203e203dc42b00f501fe002846a80c70ffc687808b178d010e03f813f0a7a010c03180730329018e974807e8087001403f846d07aa04fc29e803f00864ba405280d11ddd010e002807f08da0f5401f813f0a7a071c02193f50842448420383fb01863e0c0318ecd01ba0a8c8db8f8a8087001403f846d07aa00fc09f853d038e02940218ecc80ff308c29f407b8c620d4a035c273051a0baa034c0690f9a06e2034c07304ad003e0078069160200dc0f5820300de2f9a034d405020a01a4921863300f501a6082818f00fd019e31784d080a3014481a405580aa42d2031cf83015a3e1202cc05921de02d48734059800202b487f4019803242fa02ac0ad21790146056903c809f02bc8194047809e032c023404fa1a2037486d40478152434a017c0cb207100ae06e90ec804b443c05690fa80430014236401f8606007c56a865900a1007e010801f15f100865a5802100622cbc21c8487226e21f41cc863c804300c40314019815a42da00ac0330056009401b801515be0c1c1a48ad6802b00640158025006e14f400a82f706120c14576871d0496026c0514019804a00641678309068d006600c802f01b600842a8802b004a0054035806f008e09441f18436804300940108309009e01bc1a3404f80420c14184802525d201bc5764021804a00840198ade80430c1c04192e900560bdc06d802104a900ae05983fc8033009400a802b07fa31941448069009e07dc00c402b804a005401580db008e4012015c0250cb200ac028c32f006d00ae10181f706ea028200ccadf05fe2bfa00ac015020a005401a80190a7a18bc02c801507c24bec02a401985ee016429e801501020f64033809d0e3a00ac00c8051010d006602e8018810f484c81280af204d020629e801505ee03d43a786d70de20f840804059802a0122015c2f7010d005600a802b05ee45da015c025007600ac01f81bb002a0164040809181be034c048800101764a8c768409181be41d479892a30125020602c80df018a024404040c5800202ac79940bb81be000405a8f2e812702b479c409181be0374798408181be3d1a02cc53d0c620abc8f392e9201a01cc0408059060e0d441b3835709de31b202ccca316e2324427a8ca0802b00ac01f81bb004a02441748091004a4eac048803b002a0244012803b005603bc06182f7007e06ec917827300b20f6c38e81908123034c015803f037600ec07680910a7a0a8c04980bb000202d40558f95236e3e6a05dcf9901ba02b47d591b71f41024e96388870d0646c40498fab016e3e82049c0b501563e8a048cfa5000202d40558f971f3e4b0c7d3403f81d200fa021d1bf018500fe01581d7008600fc04980ba808700ac0eb8786807f0bdc0ea402b85ee00ac001d287000500ae01f802b07f900fe012809080570bdc015802101b500ae0218025005e00ac062834d06ee0c749d7918907da204489b8ec3007d031618480e4805700bc015827b0612094201dc03b05ee4a1c001803b05ee11b42f280e900760f5405d82f70a16075404940bb85ee11b4285918b26420034225810e8047008c00d40b9a1ea02b48834095a092037481a407f801e00aa01dc025007601fc048c09109960464015407f8076117407180250bce17940dd801700b601fc04a81e501432dc418292e903dd02565ae8113183101fe01d80250376179c02d85e5002e0254012845d00fe035c17b81e5034e2dc45d1830507a604b40f74095a5d2403203fd3bf03ca013e5b882ff172100ee027803b0141013e02781bb0bca179c2e08073010201fc00b8095194a245c5b8407f80fe020404a876519490256974830701071f3463a408199160c1c9748c6680ff0c24182807f0eca4ba466e407f860a0c249748cfa809f00ec06d8477008600bc015803b009e40bc039818d04aa0ab47de8250809f044418482550eca0ab201dc04f07fa036c01782f7007501d68348028809f17940dd85e7004a0bdc9748c65009e113c03a832107a6054421580d503521b144e44075a5b23fbc92a924900ea1eec044874b0ea60294124828b00fe1f3404140758c6224043e183e9055e02940628029275a) (q (ReplayFast.packedGroup 6 0x5402a4005803a036c01580030022004c0038005001a03240d0400d80420004909805700f6013a002c0070022000c186801d004201ac93385af00ba101400680050109003600e800300020f841f1815900ca08f2002c00300020e9c94180488007008c010800501a2007c001800d02a60094214400d8042000400d800d001e03bc1f180330059003e010800501a2007c001801d001a06942d0809d006a0abc280808880070074000801b001a0014010800301f600a4023928d0b5a0f84228810a8007000c36d811b0de1000e00e800100360034002802100820f841f1845102be1db48ea82bf0efe1b64001400d809a0016006800508da030c0108001013a462c22483df05420474066400d80460254000800d2426501440193e7001e4e0a006c03901860064010809d006a03fc1898017006e0434006403980324efc06180210162023c7b14037a02e3d6c28b901e801b030c00680451eb500c601080fb012a00fc000803725ae0adc0f3401b80861eb401c803b013a008400d801d0062039c87f403b8e3210a43ad802123f62c843a440398002045c01c803b006d00e63cb803880773a84063403982fe0032016c0011d4200da00dc04b092a008400d801d00b1006e01c802d0d724f2424a80210076014400d8035059500e601681530ae201440758016805b00b40478018805b12540108039000217bc0148573005a012c029402d892a00b2025c051009500b60108039000217bc01485710f3a00b2029c115006d014603c80188097308c00b40458eee096201fc021019500c6456816b01b602ca00fc0d3012a02ca00cc0010032007c0378cc0804f000408240198032034401080f8803300840008019006e026c07f8001003200dc04d8023004200c45a280e30175006600c87cd186200140158021013a00d4611811d17fe020c0318f1f060a2fb200cc043088e006401581130096005c3e68045004e00fa025c09d0056008403f40198056044c5b18019008700840904019805600845e98777052600645e887cd0e46034c5d880cb184600d408e80eb1642014c031835e807f30c46f182931bc900c6000802b157a00dc01185c1168e00c42a1935f04fe3a84588402b8142008407f802300021652013d1e71af9008e04c802180020314082401d8002048a00cc447036e091a000c01d005603f40008741021e00ac00080c50032421c004815301d2001c05f92c70a4e02f4010401981fa00ac00093790e8e008c0628019006a02940484001807e03f40158027115a031416380f30002018405e911d01ba43e2000c0fd0056009c06282c7000100fe01580c501fa009c163801700030014990803f0001009e01380d101e9009e07e8027002e0014990803f0115009e01380fd0056008c06280bd00e6010c03c91090f26012c1fb88871e7200d40ca4043805601cc5f6804319461f34660404b8156024a01dc03b018202d479b403b9e7a02bc79c402d809602dc05491048057007404c40259d420c2a010d2230e8e4cda00ec01d018a017a00ec02d0042014406a801701ae0274157801d00520184034401d81ae027415780d5002e008c06c8025151222b406f807700c2020402d801d1d75009606b809d055e035400b803b0e8a040408392d900c2177c015802480a3008406a800500a201b403a403b807601f203ac0750ea101b600280d501ae0364051803b07d201dc03e402181ae01b401083d7061603aa036c0d5002e00b4030937902de025c07080b90e8e00ec0564057825604a2016c0d701aa00b4072805723664de408880cf0d1a004409280d9014603147e4402d805a035c03680a3018a0aba036c0d700da017e06b809b010d014606b8196805b0354046804f01461d043a3809f005a4c84010805f0316003401d8126805b02340278747005a00ec809402d809e031406a8017011a1d1c06b802d00f203b2016c02d0f9a0422027c04f00a103b601d901481cf047c047808280d3035402b8068819f035402b9379005d021e09e80ba8107020c02987cd010e04b4293800501ce033c62340e781a203b4226846d013204bc23583a726461704208803703ee4fda043c0830a4e033c6238e0b01a6039a029c0530389020e09881c700a6149c04e807f823a1094002885d02d9014e29380a101fe149c0298037003604c40c78423004201fc6938099074e10cc22480c30b82059c3c3846f010630943bb808704e1020e00d818f08de03c4081864d010504c63e6812d819e3762029c053004504ae05780a9208104a681e80b72091049e27f8fcc824b39cc06e8e68823f023c0678e0e81df03bc86b80a921b103be05b80af21b5019e03393ab0919019e9d580ef017e4b9403340fb812a047c07d806da78e01b408040fb824e03ec972810081f700f404d80fb0249049e04d80fb05c2049638c850c824702542f74121813a03fa08fca8900510476611927d0149045e1d38020812b035c04a8033006101a69bc88ad00d1025601980d7003e1f341ca402f812a02a401740cb800a1d42044c3130111015608b8054809f032c027411b813a153a08cc09b0175045e06580af216504567e381792091044e0f581f716c5015e06a80d701ca46cc3418056822346cc9248013278100ae05b802a821f027404f40ab816a02ac88740ada17602b486140b98172032c05790ec821b) (ReplayFast.packedGroup 3 0x8c23004d000601180010056008404a801d01b600140019213009e001c02b4003800a007406d80950002000c010845303ba4bb407d83e100920104003c11902a5001600e80db000616bc7648095000200ac0109213000a46c48db8683005e2374033803d2139001601580012426001401093eb00ba4272002c0010056000c010830d04e600140038071107246dc909802f23c200c2003c00500060c3400e8095000200ac01080072426003402780090016472400880a6800f003c0058009000a000c18680950042001c8e4837b002300f4759400780060c340108006801f000c07b801c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30701 : (runProg 6 (evenMask 217) (s30701,get4 s30701 0) p30701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h8 h60 h64 h72 h80 h84 h100 h103 h120 h124 h126 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30701 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z7411 u80 80),(R u1 Z5 1)⟩,⟨Z793,Z4402,Z793,Z793⟩,⟨(R u93 Z1486 93),Z5216,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2304 45),(R (R (R Z5767 u100 100) u103 103) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,Z7539,(R u65 Z232 65)⟩,⟨Z1095,(R Z4618 u127 127),Z1095,Z1095⟩,⟨Z1723,(R (R Z5332 u84 84) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z6362,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,Z7770,(R u65 Z447 65)⟩,⟨(R u8 Z1209 8),(R Z4969 u100 100),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1967,(R Z5463 u127 127),Z1967,Z1967⟩,⟨(R Z2731 u125 125),(R Z6943 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u4 Z583 4),Z4198,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨Z1383,Z5091,Z1383,Z1383⟩,⟨Z2185,Z5602,Z2185,Z2185⟩,⟨Z3045,Z7107,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R Z7432 u80 80),(R u65 Z32 65)⟩,⟨Z907,(R Z4474 u100 100),Z907,Z907⟩,⟨(R u93 Z1528 93),(R Z5246 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),(R Z5842 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3677,Z7612,(R Z295 u72 72)⟩,⟨Z1124,(R Z4670 u127 127),Z1124,Z1124⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5364 u84 84),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2522,Z6470,Z2522,Z2522⟩⟩,⟨⟨Z502,Z4070,Z7835,Z502⟩,⟨(R u93 Z1281 93),(R Z5001 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1999,(R Z5502 u127 127),Z1999,Z1999⟩,⟨(R u126 Z2780 126),Z6975,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4236,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1410,(R Z5126 u127 127),Z1410,Z1410⟩,⟨Z2217,(R Z5653 u100 100),Z2217,Z2217⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7138,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,(R Z7455 u80 80),(R u65 Z70 65)⟩,⟨(R Z983 u84 84),Z4520,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1566 29),(R Z5271 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z6114,Z2382,Z2382⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3724,Z7654,(R (R Z349 u72 72) u103 103)⟩,⟨Z1147,Z4916,Z1147,Z1147⟩,⟨(R u4 Z1837 4),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2555 113),Z6606,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z533,Z4123,Z533,Z533⟩,⟨Z1330,Z5024,Z1330,Z1330⟩,⟨Z2083,(R Z5532 u100 100),Z2083,Z2083⟩,⟨(R u120 Z2878 120),Z7011,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4310 u84 84) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1426 60),(R Z5151 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,(R Z5682 u103 103),Z2242,Z2242⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7207,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,Z7493,(R u65 Z129 65)⟩,⟨(R u4 Z1003 4),(R (R Z4559 u100 100) u103 103),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1637,(R Z5302 u127 127),Z1637,Z1637⟩,⟨(R u64 Z2441 64),(R Z6303 u80 80),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3793,Z7721,(R u8 (R u4 Z366 4) 8)⟩,⟨Z1181,(R (R Z4942 u84 84) u100 100),Z1181,Z1181⟩,⟨Z1943,Z5437,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6905,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z558,(R Z4152 u100 100),Z558,Z558⟩,⟨Z1353,Z5064,Z1353,Z1353⟩,⟨Z2157,(R Z5561 u103 103),Z2157,Z2157⟩,⟨(R u113 Z2934 113),(R Z7073 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,Z4343,Z776,Z776⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5186 u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2269,(R Z5724 u127 127),Z2269,Z2269⟩,⟨Z3333,Z7320,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R Z7416 u80 80),(R u65 Z20 65)⟩,⟨(R u8 Z797 8),Z4422,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1491 93),Z5223,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),(R (R Z5782 u100 100) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z247,Z3635,Z7543,Z247⟩,⟨Z1106,(R Z4625 u103 103),Z1106,Z1106⟩,⟨Z1736,(R (R Z5339 u84 84) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z475,Z3886,Z7776,Z475⟩,⟨(R u8 Z1218 8),(R Z4978 u127 127),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1972,(R Z5467 u100 100),Z1972,Z1972⟩,⟨(R (R Z2756 u56 56) u62 62),Z6948,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z595,Z4207,Z595,Z595⟩,⟨Z1391,Z5095,Z1391,Z1391⟩,⟨Z2189,(R Z5610 u100 100),Z2189,Z2189⟩,⟨(R Z3049 u124 124),Z7111,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3488,(R Z7438 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z930 u84 84),Z4486,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1532 93),Z5253,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z5907,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3683,Z7633,(R Z299 u72 72)⟩,⟨Z1132,(R Z4691 u127 127),Z1132,Z1132⟩,⟨Z1819,(R Z5368 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z6486,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z508,Z4080,Z508,Z508⟩,⟨(R u93 Z1293 93),Z5005,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2031,Z5512,Z2031,Z2031⟩,⟨Z2805,Z6980,Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4254 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1414,Z5133,Z1414,Z1414⟩,⟨Z2221,Z5657,Z2221,Z2221⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7150,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3534,(R Z7462 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z988,Z4527,Z988,Z988⟩,⟨(R u93 Z1580 93),Z5278,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6130,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z3737,Z7671,(R u8 (R u4 Z354 4) 8)⟩,⟨Z1158,Z4926,Z1158,Z1158⟩,⟨(R u45 Z1879 45),(R (R Z5407 u84 84) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),Z6683,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z539,(R Z4128 u84 84),Z539,Z539⟩,⟨Z1336,(R Z5031 u103 103),Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z5536,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7020,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z729,Z4316,Z729,Z729⟩,⟨Z1430,Z5158,Z1430,Z1430⟩,⟨Z2246,Z5693,Z2246,Z2246⟩,⟨Z3237,Z7285,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3577,Z7504,(R u8 (R u4 Z147 4) 8)⟩,⟨(R u4 Z1008 4),(R Z4567 u100 100),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5316 u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2455 64),(R Z6310 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3813,Z7734,(R u8 (R u4 Z370 4) 8)⟩,⟨Z1193,(R (R Z4951 u84 84) u127 127),Z1193,Z1193⟩,⟨Z1948,Z5445,Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6920,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z562,(R Z4158 u103 103),Z562,Z562⟩,⟨Z1358,Z5068,Z1358,Z1358⟩,⟨Z2161,Z5572,Z2161,Z2161⟩,⟨(R u126 Z2979 126),(R Z7077 u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z781,Z4351,Z781,Z781⟩,⟨(R u29 Z1471 29),(R (R Z5198 u84 84) u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5731 u103 103) u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3341,Z7364,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z7423 u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4436,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R Z5227 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5797,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z267,Z3644,Z7559,Z267⟩,⟨Z1113,(R Z4631 u103 103),Z1113,Z1113⟩,⟨(R Z1762 u100 100),(R Z5352 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2513 113),Z6414,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z486,Z4052,Z7789,Z486⟩,⟨(R u120 Z1242 120),(R Z4983 u103 103),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1976,Z5475,Z1976,Z1976⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6959,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4215 u100 100),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1396,Z5104,Z1396,Z1396⟩,⟨Z2205,Z5620,Z2205,Z2205⟩,⟨(R u60 Z3054 60),Z7120,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R Z7442 u80 80),(R u1 Z42 1)⟩,⟨Z934,(R Z4510 u127 127),Z934,Z934⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5260 u103 103),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6042 u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u8 Z309 8),Z3708,Z7641,(R u8 Z309 8)⟩,⟨Z1137,(R Z4905 u84 84),Z1137,Z1137⟩,⟨(R u4 Z1825 4),(R (R Z5375 u84 84) u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2531 49),Z6527,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z518,(R Z4092 u103 103),Z518,Z518⟩,⟨Z1315,(R Z5012 u100 100),Z1315,Z1315⟩,⟨(R u8 Z2037 8),(R Z5520 u127 127),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2820 120),Z6994,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z692,(R Z4270 u84 84),Z692,Z692⟩,⟨Z1418,(R Z5140 u103 103),Z1418,Z1418⟩,⟨Z2225,(R (R Z5664 u100 100) u103 103),Z2225,Z2225⟩,⟨(R u60 Z3076 60),Z7165,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R Z7472 u80 80),(R u1 Z101 1)⟩,⟨Z993,Z4533,Z993,Z993⟩,⟨(R u93 Z1591 93),(R Z5285 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2396 45),Z6142,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3756,Z7689,(R u8 (R u4 Z358 4) 8)⟩,⟨Z1169,Z4931,Z1169,Z1169⟩,⟨(R u109 Z1906 109),(R Z5421 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6891,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,⟨Z1343,(R Z5041 u127 127),Z1343,Z1343⟩,⟨Z2136,(R (R Z5543 u100 100) u103 103),Z2136,Z2136⟩,⟨(R (R u120 Z2891 120) u128 128),Z7057,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z748,Z4326,Z748,Z748⟩,⟨Z1440,(R Z5165 u103 103),Z1440,Z1440⟩,⟨(R u60 Z2252 60),(R Z5710 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7297 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3591,Z7510,(R u8 (R u4 Z159 4) 8)⟩,⟨(R u29 Z1056 29),(R (R Z4586 u100 100) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5321 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u128 128),(R Z6323 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u8 Z377 8),Z3841,Z7742,(R u8 Z377 8)⟩,⟨Z1198,Z4957,Z1198,Z1198⟩,⟨Z1954,Z5449,Z1954,Z1954⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6935 u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u4 Z567 4),Z4168,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1368,(R Z5077 u84 84),Z1368,Z1368⟩,⟨Z2176,(R Z5588 u100 100),Z2176,Z2176⟩,⟨(R Z2996 u124 124),Z7083,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u8 Z785 8),Z4370,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u29 Z1476 29),(R Z5203 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5738,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3359,Z7393,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R Z7427 u80 80),(R u65 Z28 65)⟩,⟨Z883,(R Z4466 u127 127),Z883,Z883⟩,⟨(R u29 Z1505 29),Z5236,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),(R (R Z5822 u103 103) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z291,Z3671,Z7573,Z291⟩,⟨Z1118,Z4651,Z1118,Z1118⟩,⟨Z1787,(R Z5357 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2517 113),Z6454,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z497,Z4062,Z7806,Z497⟩,⟨(R u29 Z1260 29),Z4991,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1989,(R Z5483 u103 103),Z1989,Z1989⟩,⟨(R u126 (R u120 Z2774 120) 126),Z6971,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z618,(R Z4224 u103 103),Z618,Z618⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨Z2211,Z5633,Z2211,Z2211⟩,⟨(R u60 Z3060 60),Z7130,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R Z7447 u80 80),(R u65 Z66 65)⟩,⟨Z960,(R Z4515 u100 100),Z960,Z960⟩,⟨(R u29 Z1556 29),(R Z5267 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6070,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z340,Z3716,Z7646,Z340⟩,⟨Z1143,(R Z4911 u100 100),Z1143,Z1143⟩,⟨(R u4 Z1831 4),(R (R Z5382 u84 84) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z528,(R Z4118 u127 127),Z528,Z528⟩,⟨Z1322,(R Z5016 u100 100),Z1322,Z1322⟩,⟨(R u8 Z2045 8),Z5525,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2870 120),Z7002,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z696,(R (R Z4276 u84 84) u100 100),Z696,Z696⟩,⟨(R u60 Z1422 60),(R Z5147 u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2238,(R Z5672 u103 103),Z2238,Z2238⟩,⟨(R u126 Z3201 126),(R Z7191 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R Z7484 u80 80),(R u65 Z125 65)⟩,⟨Z998,(R Z4551 u127 127),Z998,Z998⟩,⟨(R u64 Z1624 64),Z5292,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2412 109),Z6238,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z362 8),Z3763,Z7699,(R u8 Z362 8)⟩,⟨Z1175,(R Z4938 u84 84),Z1175,Z1175⟩,⟨Z1925,Z5426,Z1925,Z1925⟩,⟨(R u113 Z2603 113),Z6895,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,⟨Z1348,Z5058,Z1348,Z1348⟩,⟨Z2150,Z5552,Z2150,Z2150⟩,⟨Z2916,(R Z7069 u80 80),Z2916,Z2916⟩⟩,⟨⟨(R Z771 u80 80),(R Z4332 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1460 u84 84),Z5172,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 Z2258 60),(R Z5717 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3320,(R Z7301 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z218,Z3596,Z7520,Z218⟩,⟨(R u93 Z1082 93),(R Z4592 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5328 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6343 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7752,(R u65 Z434 65)⟩,⟨Z1202,(R Z4965 u127 127),Z1202,Z1202⟩,⟨Z1961,(R Z5456 u103 103),Z1961,Z1961⟩,⟨(R u113 Z2714 113),(R Z6939 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u4 Z576 4),(R Z4187 u127 127),(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1377,(R Z5083 u84 84),Z1377,Z1377⟩,⟨Z2181,(R Z5598 u100 100),Z2181,Z2181⟩,⟨(R u60 Z3006 60),Z7093,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z789,(R Z4384 u100 100),Z789,Z789⟩,⟨(R u29 Z1481 29),Z5211,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2300 45),(R Z5754 u100 100),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3393,(R Z7403 u80 80),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R Z7412 u80 80),(R u1 Z15 1)⟩,⟨(R u8 Z794 8),Z4403,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1487 93),Z5217,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),(R Z5769 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,Z7540,(R u65 Z233 65)⟩,⟨Z1096,(R Z4619 u127 127),Z1096,Z1096⟩,⟨Z1729,(R Z5333 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z6366,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z459,Z3883,Z7771,Z459⟩,⟨Z1212,Z4970,Z1212,Z1212⟩,⟨Z1968,(R Z5464 u100 100),Z1968,Z1968⟩,⟨Z2734,(R Z6944 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u4 Z585 4),Z4202,(R u4 Z585 4),(R u4 Z585 4)⟩,⟨Z1388,(R Z5092 u100 100),Z1388,Z1388⟩,⟨Z2186,Z5603,Z2186,Z2186⟩,⟨(R (R Z3046 u124 124) u127 127),Z7108,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R Z7434 u80 80),(R u65 Z34 65)⟩,⟨Z908,(R Z4475 u100 100),Z908,Z908⟩,⟨(R u93 Z1529 93),(R Z5248 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R Z5846 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3679,Z7614,(R Z296 u72 72)⟩,⟨Z1125,(R Z4671 u127 127),Z1125,Z1125⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5365 u84 84) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2523 49),Z6478,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z504,Z4074,Z7844,Z504⟩,⟨(R u93 Z1286 93),(R Z5002 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2001,Z5509,Z2001,Z2001⟩,⟨Z2787,Z6976,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4250 u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1411,Z5127,Z1411,Z1411⟩,⟨Z2218,Z5654,Z2218,Z2218⟩,⟨(R u60 Z3066 60),Z7139,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3530,(R Z7457 u80 80),(R u65 Z71 65)⟩,⟨(R Z984 u84 84),(R Z4522 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5272 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6115,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3725,Z7658,(R (R Z350 u72 72) u103 103)⟩,⟨Z1148,(R Z4920 u127 127),Z1148,Z1148⟩,⟨(R u4 Z1838 4),(R Z5398 u84 84),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2556 113),Z6614,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z534,Z4124,Z534,Z534⟩,⟨Z1332,(R Z5028 u127 127),Z1332,Z1332⟩,⟨(R u45 Z2084 45),Z5533,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2879 120),Z7012,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4311 u84 84) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1427,(R Z5152 u100 100),Z1427,Z1427⟩,⟨Z2243,(R (R Z5686 u103 103) u127 127),Z2243,Z2243⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7215,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z7494,(R u65 Z130 65)⟩,⟨Z1004,(R (R Z4560 u100 100) u103 103),Z1004,Z1004⟩,⟨Z1643,(R Z5306 u127 127),Z1643,Z1643⟩,⟨(R u64 Z2449 64),(R Z6306 u80 80),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u8 Z367 8),Z3794,Z7725,(R u8 Z367 8)⟩,⟨Z1182,(R (R Z4944 u84 84) u103 103),Z1182,Z1182⟩,⟨Z1945,Z5438,Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6910,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z559,Z4154,Z559,Z559⟩,⟨Z1354,(R Z5065 u103 103),Z1354,Z1354⟩,⟨Z2158,(R (R Z5565 u103 103) u127 127),Z2158,Z2158⟩,⟨Z2946,(R Z7074 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z778,Z4344,Z778,Z778⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5193 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2272,(R Z5725 u103 103),Z2272,Z2272⟩,⟨Z3335,Z7330,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R Z7417 u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R Z5789 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3639,Z7544,(R u8 Z261 8)⟩,⟨Z1107,(R Z4627 u103 103),Z1107,Z1107⟩,⟨(R Z1759 u100 100),(R Z5341 u84 84),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2510 113),Z6394,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z478,Z3890,Z7780,Z478⟩,⟨Z1229,Z4979,Z1229,Z1229⟩,⟨Z1973,(R Z5468 u100 100),Z1973,Z1973⟩,⟨(R Z2757 u56 56),Z6951,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z601,Z4210,Z601,Z601⟩,⟨Z1393,Z5096,Z1393,Z1393⟩,⟨Z2197,(R Z5611 u100 100),Z2197,Z2197⟩,⟨(R (R Z3050 u124 124) u127 127),Z7112,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3489,(R Z7439 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z931 u84 84),Z4492,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5257 u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2338 45),Z6030,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3684,Z7635,Z300⟩,⟨Z1133,(R Z4692 u127 127),Z1133,Z1133⟩,⟨Z1821,(R (R Z5372 u84 84) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z6487,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z509,(R Z4083 u100 100),Z509,Z509⟩,⟨Z1304,Z5006,Z1304,Z1304⟩,⟨Z2032,(R Z5513 u103 103),Z2032,Z2032⟩,⟨Z2807,Z6984,Z2807,Z2807⟩⟩,⟨⟨Z671,(R Z4258 u84 84),Z671,Z671⟩,⟨Z1415,(R Z5137 u127 127),Z1415,Z1415⟩,⟨Z2222,Z5658,Z2222,Z2222⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7152,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3536,(R Z7464 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z990,Z4528,Z990,Z990⟩,⟨(R u93 Z1581 93),Z5279,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),Z6131,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z355 8),Z3738,Z7680,(R u8 Z355 8)⟩,⟨Z1165,(R Z4927 u100 100),Z1165,Z1165⟩,⟨(R u45 Z1885 45),(R (R Z5411 u84 84) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2578 49),(R Z6886 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z543,Z4130,Z543,Z543⟩,⟨Z1337,(R (R Z5035 u103 103) u127 127),Z1337,Z1337⟩,⟨(R u109 Z2116 109),Z5537,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u120 Z2888 120) u128 128),Z7029,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z745,Z4318,Z745,Z745⟩,⟨(R u60 Z1431 60),Z5159,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2248 60),(R Z5701 u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7294 u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z3578,Z7505,(R u8 (R u4 Z148 4) 8)⟩,⟨(R u4 Z1009 4),(R Z4568 u100 100),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5317 u84 84) u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2457,(R Z6311 u80 80),Z2457,Z2457⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3818,Z7735,(R u8 (R u4 Z371 4) 8)⟩,⟨Z1195,Z4952,Z1195,Z1195⟩,⟨Z1949,(R Z5446 u103 103),Z1949,Z1949⟩,⟨Z2628,(R Z6932 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z563,(R Z4159 u103 103),Z563,Z563⟩,⟨Z1360,(R Z5072 u127 127),Z1360,Z1360⟩,⟨Z2162,(R Z5576 u127 127),Z2162,Z2162⟩,⟨(R u126 Z2989 126),(R Z7078 u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u8 Z782 8),(R Z4366 u127 127),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u29 Z1472 29),(R Z5199 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2290 u100 100),Z5732,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3351,Z7377,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z7424 u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4443,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),Z5229,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R Z5801 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z281,Z3647,Z7567,Z281⟩,⟨Z1114,(R (R Z4646 u103 103) u127 127),Z1114,Z1114⟩,⟨Z1763,(R (R Z5353 u84 84) u100 100),Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z6418,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z488,Z4055,Z7797,Z488⟩,⟨(R (R Z1248 u72 72) u84 84),Z4985,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1983,Z5476,Z1983,Z1983⟩,⟨(R u120 Z2764 120),Z6960,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4216 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1400,(R Z5105 u100 100),Z1400,Z1400⟩,⟨Z2207,(R Z5624 u127 127),Z2207,Z2207⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7122,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R Z7444 u80 80),(R u1 Z43 1)⟩,⟨Z936,(R Z4511 u127 127),Z936,Z936⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨(R u109 Z2359 109),(R Z6043 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z310 8),Z3710,Z7643,(R u8 Z310 8)⟩,⟨Z1138,Z4906,Z1138,Z1138⟩,⟨(R u4 Z1827 4),(R (R Z5376 u84 84) u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u49 Z2532 49),Z6534,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z519,Z4095,Z519,Z519⟩,⟨Z1316,(R (R Z5013 u100 100) u103 103),Z1316,Z1316⟩,⟨(R u8 Z2039 8),(R Z5522 u100 100),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6995,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z693,(R Z4271 u84 84),Z693,Z693⟩,⟨Z1419,Z5141,Z1419,Z1419⟩,⟨Z2235,(R Z5666 u100 100),Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7168,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3543,(R Z7474 u80 80),(R u1 Z102 1)⟩,⟨(R u4 Z995 4),Z4534,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u93 Z1593 93),(R Z5286 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2397 45),Z6146,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3758,Z7691,(R u8 (R u4 Z359 4) 8)⟩,⟨Z1170,Z4932,Z1170,Z1170⟩,⟨(R u109 Z1917 109),Z5422,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z6892,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z548,Z4140,Z548,Z548⟩,⟨Z1344,Z5042,Z1344,Z1344⟩,⟨Z2138,(R Z5545 u100 100),Z2138,Z2138⟩,⟨(R (R u120 Z2892 120) u128 128),Z7062,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z750,Z4327,Z750,Z750⟩,⟨Z1442,(R Z5166 u103 103),Z1442,Z1442⟩,⟨(R u60 Z2254 60),(R Z5711 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),(R Z7298 u80 80),(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3593,Z7514,(R u8 (R u4 Z160 4) 8)⟩,⟨(R u93 Z1070 93),(R (R Z4587 u100 100) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5322 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2483 u80 80),(R Z6326 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z406,Z3854,Z7743,Z406⟩,⟨Z1199,(R Z4958 u103 103),Z1199,Z1199⟩,⟨Z1956,(R Z5453 u127 127),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z6936 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u4 Z570 4),Z4170,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1369,(R (R Z5078 u84 84) u100 100),Z1369,Z1369⟩,⟨Z2177,Z5589,Z2177,Z2177⟩,⟨Z2999,Z7084,Z2999,Z2999⟩⟩,⟨⟨(R u8 Z786 8),Z4374,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u29 Z1477 29),(R (R Z5207 u84 84) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),(R Z5742 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3361,(R Z7398 u80 80),Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3458,(R Z7428 u80 80),(R u65 Z29 65)⟩,⟨Z894,(R Z4467 u127 127),Z894,Z894⟩,⟨(R u29 Z1506 29),(R Z5237 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R (R Z5827 u103 103) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z292,Z3672,Z7576,Z292⟩,⟨Z1119,Z4652,Z1119,Z1119⟩,⟨Z1788,(R Z5358 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2518 113),Z6458,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z498,Z4064,Z7810,Z498⟩,⟨(R u29 Z1261 29),(R Z4992 u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1994,(R (R Z5487 u103 103) u127 127),Z1994,Z1994⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6972,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4231,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1407,(R Z5114 u127 127),Z1407,Z1407⟩,⟨Z2212,(R Z5637 u127 127),Z2212,Z2212⟩,⟨(R u60 Z3061 60),Z7131,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R Z7451 u80 80),(R u65 Z67 65)⟩,⟨Z962,(R Z4516 u100 100),Z962,Z962⟩,⟨(R u29 Z1557 29),(R Z5268 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6102,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z343,Z3718,Z7650,Z343⟩,⟨Z1144,Z4912,Z1144,Z1144⟩,⟨(R u4 Z1833 4),(R Z5385 u84 84),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u113 Z2552 113),Z6562,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z529,(R Z4119 u127 127),Z529,Z529⟩,⟨Z1327,(R (R Z5020 u100 100) u127 127),Z1327,Z1327⟩,⟨(R u8 Z2048 8),Z5526,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2872 120),Z7005,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z714,(R Z4294 u84 84),Z714,Z714⟩,⟨(R u60 Z1423 60),(R Z5148 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2239,Z5675,Z2239,Z2239⟩,⟨(R u126 Z3202 126),(R Z7195 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R Z7486 u80 80),(R u65 Z126 65)⟩,⟨(R u4 Z999 4),(R Z4552 u127 127),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u64 Z1625 64),Z5293,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2421 109),(R Z6294 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3765,Z7706,(R u8 Z363 8)⟩,⟨Z1177,(R Z4939 u84 84),Z1177,Z1177⟩,⟨Z1930,(R Z5430 u127 127),Z1930,Z1930⟩,⟨(R u113 Z2604 113),Z6897,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z555,Z4147,Z555,Z555⟩,⟨Z1349,Z5059,Z1349,Z1349⟩,⟨Z2151,Z5554,Z2151,Z2151⟩,⟨(R u113 Z2921 113),(R Z7070 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4334,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5173,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2261 60),Z5718,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3325,(R Z7305 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3613,Z7523,(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z4595,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5329 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6350,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7757,(R u65 Z440 65)⟩,⟨Z1203,Z4966,Z1203,Z1203⟩,⟨Z1962,Z5457,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z6940 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u4 Z579 4),(R Z4188 u127 127),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1380,(R (R Z5087 u84 84) u127 127),Z1380,Z1380⟩,⟨Z2182,Z5599,Z2182,Z2182⟩,⟨(R u60 Z3009 60),Z7095,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z790,Z4386,Z790,Z790⟩,⟨(R u29 Z1483 29),(R Z5212 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),(R Z5756 u100 100),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3395,(R Z7405 u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R Z7414 u80 80),(R u1 Z18 1)⟩,⟨(R u8 Z795 8),(R Z4418 u127 127),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1489 93),(R Z5221 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2307 45),(R (R Z5773 u100 100) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,Z7541,(R u65 Z239 65)⟩,⟨Z1101,(R Z4620 u127 127),Z1101,Z1101⟩,⟨Z1730,(R Z5334 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z6370,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z471,Z3884,Z7773,Z471⟩,⟨(R u8 Z1213 8),(R Z4971 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1969,(R (R Z5465 u100 100) u103 103),Z1969,Z1969⟩,⟨Z2744,Z6946,Z2744,Z2744⟩⟩,⟨⟨Z588,Z4203,Z588,Z588⟩,⟨Z1389,Z5093,Z1389,Z1389⟩,⟨Z2187,(R Z5607 u127 127),Z2187,Z2187⟩,⟨(R (R Z3047 u124 124) u127 127),Z7109,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R Z7435 u80 80),Z35⟩,⟨Z926,(R Z4476 u100 100),Z926,Z926⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5250 u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2333 45),(R Z5856 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3680,Z7616,(R Z297 u72 72)⟩,⟨Z1128,(R Z4672 u127 127),Z1128,Z1128⟩,⟨(R Z1815 u100 100),(R Z5366 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2524 49),Z6482,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z506,Z4078,Z7846,Z506⟩,⟨(R u93 Z1287 93),Z5003,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2003,Z5510,Z2003,Z2003⟩,⟨Z2801,Z6977,Z2801,Z2801⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4251 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1412,(R Z5128 u100 100),Z1412,Z1412⟩,⟨Z2219,(R Z5655 u103 103),Z2219,Z2219⟩,⟨(R u60 Z3067 60),Z7145,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7459 u80 80),Z88⟩,⟨(R Z985 u84 84),(R Z4523 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5276 u100 100) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2384 45),Z6118,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3733,Z7667,(R (R Z351 u72 72) u103 103)⟩,⟨Z1154,Z4922,Z1154,Z1154⟩,⟨Z1871,(R (R Z5402 u84 84) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z6681,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z536,(R Z4126 u84 84),Z536,Z536⟩,⟨Z1333,(R Z5029 u103 103),Z1333,Z1333⟩,⟨(R u45 Z2089 45),(R Z5534 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2882 120),Z7014,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z722,(R (R Z4312 u84 84) u127 127),Z722,Z722⟩,⟨(R u60 Z1428 60),(R (R Z5156 u100 100) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2244,Z5688,Z2244,Z2244⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7255,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3574,Z7495,(R Z139 u68 68)⟩,⟨(R u4 Z1005 4),(R Z4563 u100 100),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R Z1653 u80 80),(R Z5313 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u64 Z2451 64),(R Z6307 u80 80),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R u8 Z368 8),Z3799,Z7728,(R u8 Z368 8)⟩,⟨Z1184,(R Z4946 u84 84),Z1184,Z1184⟩,⟨Z1946,(R Z5442 u127 127),Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z6915,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z560,Z4155,Z560,Z560⟩,⟨Z1355,Z5066,Z1355,Z1355⟩,⟨Z2159,Z5567,Z2159,Z2159⟩,⟨(R u60 Z2962 60),(R Z7075 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u8 Z779 8),Z4347,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u29 Z1469 29),(R Z5194 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,(R Z5726 u103 103),Z2275,Z2275⟩,⟨Z3337,Z7332,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R Z7419 u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4427,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5225 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R Z5791 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3641,Z7546,(R u8 Z262 8)⟩,⟨Z1108,(R Z4628 u103 103),Z1108,Z1108⟩,⟨(R Z1760 u100 100),(R (R Z5342 u84 84) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z480,Z4050,Z7784,Z480⟩,⟨(R u120 Z1231 120),Z4980,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1974,(R (R Z5472 u100 100) u127 127),Z1974,Z1974⟩,⟨(R (R Z2758 u56 56) u62 62),Z6953,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z607,Z4211,Z607,Z607⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨Z2198,(R Z5612 u100 100),Z2198,Z2198⟩,⟨(R Z3051 u127 127),Z7115,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3491,(R Z7440 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z932 u84 84),Z4494,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1534 93),(R Z5258 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z6033,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z302 8),Z3688,Z7638,(R u8 Z302 8)⟩,⟨Z1134,(R Z4707 u127 127),Z1134,Z1134⟩,⟨(R u4 Z1822 4),(R (R Z5373 u84 84) u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2529 49),Z6510,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z511,(R Z4084 u100 100),Z511,Z511⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨(R u8 Z2034 8),Z5514,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2810 u56 56),Z6990,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z684,(R Z4262 u84 84),Z684,Z684⟩,⟨Z1416,(R Z5138 u100 100),Z1416,Z1416⟩,⟨Z2223,(R Z5662 u127 127),Z2223,Z2223⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7154,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3538,(R Z7466 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z991,Z4531,Z991,Z991⟩,⟨(R u93 Z1582 93),Z5280,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z6134,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3739,Z7683,(R u8 Z356 8)⟩,⟨Z1166,Z4928,Z1166,Z1166⟩,⟨(R u45 Z1886 45),Z5419,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2579 49),Z6889,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z544,Z4132,Z544,Z544⟩,⟨Z1341,Z5036,Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R Z5541 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2889 120),(R Z7053 u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z746,Z4320,Z746,Z746⟩,⟨(R u60 Z1432 60),Z5160,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2249,(R Z5708 u100 100),Z2249,Z2249⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7295 u80 80),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z153 4) 8),Z3579,Z7506,(R u8 (R u4 Z153 4) 8)⟩,⟨Z1042,(R Z4571 u100 100),Z1042,Z1042⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5318 u84 84),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2466,(R Z6314 u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3823,Z7739,(R u8 (R u4 Z372 4) 8)⟩,⟨Z1196,Z4955,Z1196,Z1196⟩,⟨Z1950,Z5447,Z1950,Z1950⟩,⟨(R u60 Z2648 60),(R Z6933 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z564,Z4163,Z564,Z564⟩,⟨Z1362,(R Z5073 u84 84),Z1362,Z1362⟩,⟨Z2171,(R Z5580 u127 127),Z2171,Z2171⟩,⟨(R u126 Z2990 126),(R Z7080 u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z783,(R Z4367 u127 127),Z783,Z783⟩,⟨(R u29 Z1473 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2291 u124 124),Z5733,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3352,Z7381,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R Z7425 u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4450,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z5230,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),(R Z5806 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z282,Z3649,Z7568,Z282⟩,⟨Z1116,(R (R Z4647 u103 103) u127 127),Z1116,Z1116⟩,⟨Z1765,(R Z5354 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6426,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z491,Z4056,Z7803,Z491⟩,⟨Z1254,Z4986,Z1254,Z1254⟩,⟨Z1984,(R Z5480 u127 127),Z1984,Z1984⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6963,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4218,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1401,Z5106,Z1401,Z1401⟩,⟨Z2209,(R Z5627 u103 103),Z2209,Z2209⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7128,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R Z7445 u80 80),(R u1 Z44 1)⟩,⟨Z941,(R Z4512 u127 127),Z941,Z941⟩,⟨(R u29 Z1554 29),Z5262,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6047,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z316,Z3712,Z7644,Z316⟩,⟨Z1140,Z4907,Z1140,Z1140⟩,⟨(R u4 Z1828 4),(R (R Z5377 u84 84) u100 100),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,⟨Z1318,(R Z5014 u100 100),Z1318,Z1318⟩,⟨Z2041,Z5523,Z2041,Z2041⟩,⟨(R u120 Z2867 120),Z6999,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z694,(R (R Z4274 u84 84) u100 100),Z694,Z694⟩,⟨(R u60 Z1420 60),Z5142,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2236,(R Z5667 u100 100),Z2236,Z2236⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7177,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3553,(R Z7477 u80 80),(R u1 Z103 1)⟩,⟨Z996,Z4535,Z996,Z996⟩,⟨(R Z1604 u127 127),(R Z5287 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2398 45),Z6154,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3759,Z7695,(R u8 (R u4 Z360 4) 8)⟩,⟨Z1172,(R Z4936 u127 127),Z1172,Z1172⟩,⟨(R Z1920 u103 103),(R Z5423 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),Z6893,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z550,Z4142,Z550,Z550⟩,⟨Z1345,(R Z5046 u127 127),Z1345,Z1345⟩,⟨Z2144,(R Z5546 u100 100),Z2144,Z2144⟩,⟨Z2893,Z7066,Z2893,Z2893⟩⟩,⟨⟨Z767,(R Z4329 u100 100),Z767,Z767⟩,⟨Z1445,(R Z5167 u103 103),Z1445,Z1445⟩,⟨Z2255,(R Z5712 u100 100),Z2255,Z2255⟩,⟨Z3318,(R Z7299 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3594,Z7516,(R u4 Z165 4)⟩,⟨(R u93 Z1076 93),(R (R Z4588 u100 100) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5326 u84 84) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6341 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3858,Z7746,(R u1 Z408 1)⟩,⟨Z1200,Z4960,Z1200,Z1200⟩,⟨Z1957,(R Z5454 u100 100),Z1957,Z1957⟩,⟨(R u113 Z2708 113),(R Z6937 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u4 Z573 4),Z4171,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1370,(R Z5079 u84 84),Z1370,Z1370⟩,⟨Z2178,Z5593,Z2178,Z2178⟩,⟨(R u60 Z3002 60),Z7087,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z787,Z4378,Z787,Z787⟩,⟨(R u29 Z1478 29),Z5208,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2298 45),(R Z5746 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3363,(R Z7399 u80 80),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3460,(R Z7429 u80 80),(R u65 Z30 65)⟩,⟨Z900,Z4470,Z900,Z900⟩,⟨(R u29 Z1508 29),Z5241,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z5831 u103 103) u127 127),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z293,Z3674,Z7582,Z293⟩,⟨Z1121,Z4654,Z1121,Z1121⟩,⟨Z1789,(R (R Z5362 u84 84) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6462,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z499,Z4065,Z7821,Z499⟩,⟨(R u29 Z1267 29),Z4993,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1996,(R Z5493 u127 127),Z1996,Z1996⟩,⟨(R u120 Z2776 120),Z6973,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4234,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1408,(R Z5117 u100 100),Z1408,Z1408⟩,⟨Z2214,(R Z5642 u127 127),Z2214,Z2214⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7135,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R Z7453 u80 80),(R u65 Z68 65)⟩,⟨Z979,Z4518,Z979,Z979⟩,⟨(R u29 Z1564 29),(R (R Z5269 u100 100) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6106,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3719,Z7652,(R Z347 u72 72)⟩,⟨Z1145,(R Z4913 u103 103),Z1145,Z1145⟩,⟨(R u4 Z1834 4),(R (R Z5389 u84 84) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2553 113),Z6570,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z530,(R Z4120 u127 127),Z530,Z530⟩,⟨Z1328,(R Z5021 u103 103),Z1328,Z1328⟩,⟨(R u120 Z2070 120),Z5527,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2873 120),Z7009,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4295 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1424,(R (R Z5149 u100 100) u103 103),Z1424,Z1424⟩,⟨Z2240,(R Z5679 u127 127),Z2240,Z2240⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7199 u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,Z7489,(R u65 Z127 65)⟩,⟨(R u4 Z1001 4),(R Z4555 u100 100),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u64 Z1626 64),(R Z5297 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6301 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3767,Z7710,(R u8 (R u4 Z364 4) 8)⟩,⟨Z1179,(R Z4940 u84 84),Z1179,Z1179⟩,⟨Z1936,Z5432,Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z6901,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z556,Z4148,Z556,Z556⟩,⟨Z1350,Z5062,Z1350,Z1350⟩,⟨Z2154,(R Z5558 u127 127),Z2154,Z2154⟩,⟨(R u113 Z2927 113),(R Z7071 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4336,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5177 u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2262 60),Z5719,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3327,Z7312,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3614,Z7524,(R u65 Z226 65)⟩,⟨(R u93 Z1088 93),Z4599,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5330 u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z6354,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7761,(R u65 Z441 65)⟩,⟨(R u8 Z1204 8),Z4967,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1963,Z5458,Z1963,Z1963⟩,⟨(R u113 Z2720 113),(R Z6941 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u4 Z580 4),(R Z4190 u84 84),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨Z1381,Z5088,Z1381,Z1381⟩,⟨Z2183,(R Z5600 u103 103),Z2183,Z2183⟩,⟨Z3018,Z7100,Z3018,Z3018⟩⟩,⟨⟨(R u8 Z791 8),Z4387,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u93 Z1484 93),Z5213,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R (R Z5760 u100 100) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3410,(R Z7406 u80 80),Z3410,Z3410⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R Z7415 u80 80),(R u65 Z19 65)⟩,⟨Z796,(R Z4420 u127 127),Z796,Z796⟩,⟨(R u93 Z1490 93),Z5222,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),(R (R Z5778 u100 100) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z244,Z3633,Z7542,Z244⟩,⟨Z1102,(R Z4623 u103 103),Z1102,Z1102⟩,⟨Z1735,(R Z5335 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6378,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z472,Z3885,Z7774,Z472⟩,⟨(R u8 Z1215 8),Z4974,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1971,(R Z5466 u100 100),Z1971,Z1971⟩,⟨(R (R Z2755 u56 56) u62 62),Z6947,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z594,Z4206,Z594,Z594⟩,⟨Z1390,(R Z5094 u103 103),Z1390,Z1390⟩,⟨Z2188,(R Z5608 u100 100),Z2188,Z2188⟩,⟨(R (R Z3048 u124 124) u127 127),Z7110,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3467,(R Z7436 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z927,Z4478,Z927,Z927⟩,⟨(R u93 Z1531 93),Z5252,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z5883,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z298,Z3682,Z7625,Z298⟩,⟨Z1131,Z4675,Z1131,Z1131⟩,⟨(R Z1817 u103 103),(R Z5367 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z6485,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z507,Z4079,Z507,Z507⟩,⟨(R u93 Z1292 93),(R Z5004 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,(R Z5511 u100 100),Z2030,Z2030⟩,⟨Z2802,Z6979,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4252 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1413,Z5132,Z1413,Z1413⟩,⟨Z2220,Z5656,Z2220,Z2220⟩,⟨(R u60 Z3068 60),Z7146,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3533,(R Z7461 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z986 u84 84),(R Z4524 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1569 29),(R Z5277 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z6122,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3735,Z7669,(R Z352 u103 103)⟩,⟨Z1155,Z4923,Z1155,Z1155⟩,⟨(R u45 Z1873 45),(R Z5403 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2558 113),Z6682,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z537,(R Z4127 u84 84),Z537,Z537⟩,⟨Z1335,(R Z5030 u103 103),Z1335,Z1335⟩,⟨(R u45 Z2090 45),Z5535,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2885 120),Z7016,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z724,Z4314,Z724,Z724⟩,⟨(R u60 Z1429 60),(R Z5157 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2245 60),(R Z5692 u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 Z3216 64),Z7266,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3575,Z7501,(R u8 (R u4 Z146 4) 8)⟩,⟨(R u4 Z1006 4),(R Z4564 u100 100),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R Z1654 u128 128),(R Z5314 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2454 64),(R Z6309 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u8 Z369 8),Z3811,Z7733,(R u8 Z369 8)⟩,⟨Z1186,(R Z4947 u84 84),Z1186,Z1186⟩,⟨Z1947,(R Z5444 u100 100),Z1947,Z1947⟩,⟨(R u113 Z2616 113),(R Z6917 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z561,Z4156,Z561,Z561⟩,⟨Z1356,Z5067,Z1356,Z1356⟩,⟨Z2160,(R Z5571 u127 127),Z2160,Z2160⟩,⟨(R u126 Z2978 126),(R Z7076 u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z780,Z4350,Z780,Z780⟩,⟨(R u29 Z1470 29),(R Z5197 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2281,(R Z5727 u103 103),Z2281,Z2281⟩,⟨Z3339,Z7341,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R Z7421 u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4431 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5226,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2317 109),(R (R Z5795 u103 103) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3642,Z7550,(R u8 Z263 8)⟩,⟨Z1111,(R Z4630 u103 103),Z1111,Z1111⟩,⟨(R Z1761 u100 100),(R Z5347 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2512 113),Z6406,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z483,Z4051,Z7785,Z483⟩,⟨(R u120 Z1236 120),(R Z4981 u100 100),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1975,(R Z5473 u103 103),Z1975,Z1975⟩,⟨(R (R Z2760 u56 56) u62 62),Z6957,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4212,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1395,(R Z5101 u127 127),Z1395,Z1395⟩,⟨Z2199,(R (R Z5616 u100 100) u127 127),Z2199,Z2199⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7116,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R Z7441 u80 80),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z4495,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5259,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2357 109),Z6035,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3707,Z7639,(R u8 Z308 8)⟩,⟨Z1135,Z4904,Z1135,Z1135⟩,⟨Z1824,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6525,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,⟨Z1309,(R Z5011 u127 127),Z1309,Z1309⟩,⟨Z2035,Z5516,Z2035,Z2035⟩,⟨(R u120 Z2817 120),Z6992,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z686,(R Z4266 u84 84),Z686,Z686⟩,⟨(R u60 Z1417 60),Z5139,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2224,(R Z5663 u100 100),Z2224,Z2224⟩,⟨(R u60 Z3072 60),Z7156,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R Z7468 u80 80),(R u1 Z100 1)⟩,⟨(R u4 Z992 4),Z4532,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u93 Z1590 93),(R Z5284 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z6138,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3741,Z7688,(R u8 Z357 8)⟩,⟨Z1167,(R Z4929 u103 103),Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5420,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6890,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,⟨Z1342,Z5037,Z1342,Z1342⟩,⟨Z2133,(R Z5542 u100 100),Z2133,Z2133⟩,⟨(R (R u120 Z2890 120) u128 128),Z7056,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z747,Z4322,Z747,Z747⟩,⟨(R u60 Z1433 60),(R Z5164 u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2250 60),(R (R Z5709 u100 100) u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 Z3274 64),(R Z7296 u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3589,Z7508,(R u8 (R u4 Z158 4) 8)⟩,⟨(R u29 Z1044 29),(R Z4572 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5319 u84 84) u103 103),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2472,(R Z6315 u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u8 Z373 8),Z3830,Z7741,(R u8 Z373 8)⟩,⟨Z1197,(R Z4956 u100 100),Z1197,Z1197⟩,⟨Z1951,Z5448,Z1951,Z1951⟩,⟨(R Z2651 u56 56),(R Z6934 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,⟨Z1365,(R Z5074 u84 84),Z1365,Z1365⟩,⟨Z2173,Z5587,Z2173,Z2173⟩,⟨(R u126 Z2991 126),Z7082,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z784,(R Z4368 u127 127),Z784,Z784⟩,⟨(R u29 Z1474 29),(R Z5202 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5737 u127 127),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3357,Z7390,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R Z7426 u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4451,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5234 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),(R Z5810 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z290,Z3651,Z7571,Z290⟩,⟨Z1117,(R (R Z4648 u103 103) u127 127),Z1117,Z1117⟩,⟨Z1770,(R (R Z5355 u84 84) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z6450,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z496,(R Z4058 u84 84),Z7805,Z496⟩,⟨(R u29 Z1255 29),(R Z4990 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,(R Z5482 u103 103),Z1987,Z1987⟩,⟨(R u120 Z2773 120),Z6969,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4219,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1404,Z5108,Z1404,Z1404⟩,⟨Z2210,(R (R Z5631 u103 103) u127 127),Z2210,Z2210⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7129,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R Z7446 u80 80),(R u1 Z45 1)⟩,⟨Z959,(R Z4513 u100 100),Z959,Z959⟩,⟨(R u29 Z1555 29),Z5263,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6054,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z320,Z3715,Z7645,Z320⟩,⟨Z1142,Z4910,Z1142,Z1142⟩,⟨Z1830,(R (R (R Z5381 u84 84) u100 100) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2550 113),Z6541,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z524,Z4103,Z524,Z524⟩,⟨Z1321,(R Z5015 u100 100),Z1321,Z1321⟩,⟨(R u8 Z2043 8),(R Z5524 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2869 120),Z7001,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z695,(R (R Z4275 u84 84) u100 100),Z695,Z695⟩,⟨Z1421,Z5143,Z1421,Z1421⟩,⟨Z2237,(R (R Z5671 u100 100) u127 127),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7190 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R Z7481 u80 80),(R u1 Z104 1)⟩,⟨(R u4 Z997 4),Z4536,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1606,(R (R Z5291 u103 103) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2409 109),(R Z6234 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z361 8),Z3761,Z7697,(R u8 Z361 8)⟩,⟨Z1173,(R Z4937 u84 84),Z1173,Z1173⟩,⟨Z1924,Z5425,Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z6894,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,⟨Z1347,(R Z5050 u127 127),Z1347,Z1347⟩,⟨Z2145,(R (R Z5550 u100 100) u127 127),Z2145,Z2145⟩,⟨(R u49 Z2902 49),(R Z7068 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z768,(R Z4331 u100 100),Z768,Z768⟩,⟨Z1451,(R (R Z5171 u103 103) u127 127),Z1451,Z1451⟩,⟨(R u60 Z2256 60),(R (R Z5716 u100 100) u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3319,(R Z7300 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z194,Z3595,Z7519,Z194⟩,⟨(R u93 Z1077 93),(R Z4591 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5327 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6342 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z429,Z3861,Z7748,Z429⟩,⟨Z1201,Z4961,Z1201,Z1201⟩,⟨Z1960,Z5455,Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R Z6938 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u4 Z574 4),(R Z4186 u127 127),(R u4 Z574 4),(R u4 Z574 4)⟩,⟨Z1374,(R (R Z5080 u84 84) u103 103),Z1374,Z1374⟩,⟨Z2180,(R Z5597 u127 127),Z2180,Z2180⟩,⟨(R u60 Z3005 60),Z7089,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u8 Z788 8),Z4379,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u29 Z1479 29),Z5210,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2299 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3366,(R Z7400 u80 80),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3462,(R Z7430 u80 80),(R u65 Z31 65)⟩,⟨Z906,Z4471,Z906,Z906⟩,⟨(R u93 Z1527 93),Z5242,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z5838,Z2329,Z2329⟩⟩,⟨⟨(R Z294 u72 72),Z3675,Z7597,(R Z294 u72 72)⟩,⟨Z1122,Z4655,Z1122,Z1122⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5363 u84 84) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2521 113),Z6467,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z501,Z4066,Z7825,Z501⟩,⟨Z1278,Z4997,Z1278,Z1278⟩,⟨Z1998,(R Z5498 u127 127),Z1998,Z1998⟩,⟨(R u126 Z2778 126),Z6974,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4235,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1409,Z5122,Z1409,Z1409⟩,⟨Z2215,(R Z5646 u127 127),Z2215,Z2215⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7137,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,(R Z7454 u80 80),(R u65 Z69 65)⟩,⟨Z980,Z4519,Z980,Z980⟩,⟨(R u29 Z1565 29),(R Z5270 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6111 u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3721,Z7653,(R (R Z348 u72 72) u103 103)⟩,⟨Z1146,Z4915,Z1146,Z1146⟩,⟨(R u4 Z1836 4),(R (R Z5392 u84 84) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u113 Z2554 113),Z6586,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,⟨Z1329,Z5023,Z1329,Z1329⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5531 u127 127),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u120 Z2876 120),Z7010,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4296 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1425,(R Z5150 u100 100),Z1425,Z1425⟩,⟨Z2241,(R Z5680 u103 103),Z2241,Z2241⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7200 u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3569,Z7490,(R u65 Z128 65)⟩,⟨Z1002,(R Z4556 u100 100),Z1002,Z1002⟩,⟨Z1627,Z5298,Z1627,Z1627⟩,⟨Z2435,(R Z6302 u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3773,Z7716,(R u8 (R u4 Z365 4) 8)⟩,⟨Z1180,(R Z4941 u84 84),Z1180,Z1180⟩,⟨Z1937,(R Z5433 u100 100),Z1937,Z1937⟩,⟨(R u113 Z2612 113),(R Z6902 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z557,(R Z4151 u100 100),Z557,Z557⟩,⟨Z1351,(R Z5063 u100 100),Z1351,Z1351⟩,⟨Z2156,(R Z5560 u103 103),Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R Z7072 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4338 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5182 u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2264,Z5720,Z2264,Z2264⟩,⟨Z3328,Z7318,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3615,Z7531,(R u65 Z227 65)⟩,⟨Z1091,Z4603,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5331 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),Z6358,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7769,(R u65 Z446 65)⟩,⟨(R u8 Z1207 8),Z4968,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1966,Z5459,Z1966,Z1966⟩,⟨(R u113 Z2726 113),(R Z6942 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u4 Z582 4),Z4194,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1382,Z5090,Z1382,Z1382⟩,⟨Z2184,Z5601,Z2184,Z2184⟩,⟨Z3041,Z7105,Z3041,Z3041⟩⟩,⟨⟨(R u8 Z792 8),Z4399,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u93 Z1485 93),(R Z5214 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3413,(R Z7409 u80 80),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30701 ok30701)
