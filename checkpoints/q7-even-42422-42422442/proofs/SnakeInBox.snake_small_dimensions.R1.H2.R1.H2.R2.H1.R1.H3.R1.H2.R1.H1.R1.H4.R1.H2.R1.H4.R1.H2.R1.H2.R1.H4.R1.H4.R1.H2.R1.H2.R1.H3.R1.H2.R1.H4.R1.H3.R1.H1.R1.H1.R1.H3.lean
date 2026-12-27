import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s40946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 1108016360619688046) (lf 57349)) (node (lf 1008911880251736208) (lf 774706006990356510) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125358554284164) (lf 1008893184392675358) (lf 125358554284164) (lf 125358554284164)) (node (lf 16443613413) (lf 963880277192065096) (lf 16443613413) (lf 16443613413))) (node (node (lf 1188989884648439812) (lf 3309923) (lf 972886381095862292) (lf 1188989884648439812)) (node (lf 1062944631225090188) (lf 918839886764146752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906611405) (lf 15033172046) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324303) (lf 698136016963354636) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 783705509597364358) (lf 810733699330375708) (lf 9076734941847163109446) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 7379481341585722294300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 9297969756748374245422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 65428660084791) (lf 1130494776001740822) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118208171532435) (lf 1135002771930857507) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 6641602572536254922782) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1144013269854961716) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 1130517868967493702) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138823) (lf 3506497) (lf 8707610875103090622472) (lf 1138823)) (node (lf 125906229502117) (lf 12886081600) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 109962706092076) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040927463) (lf 9371909871923351961676) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3424633) (lf 1098997066401480726) (lf 11476787339)) (node (lf 131404458746023) (lf 117657408553038) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 7895990184446622285868) (lf 1712209) (lf 1712209)) (node (lf 17248936173) (lf 1044920335097200652) (lf 17248936173) (lf 17248936173))) (node (node (lf 5570207763) (lf 819741998096760862) (lf 140751985573968) (lf 5570207763)) (node (lf 105015777091751) (lf 7379517370382741323804) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 9371810776238875213870) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913337) (lf 1130517866685792292) (lf 7986913337) (lf 7986913337))) (node (node (lf 1777813) (lf 1008906378532012067) (lf 1777813) (lf 1777813)) (node (lf 16980123837) (lf 783713201815928862) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 900819986267308086) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 118761215713360) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 1153055654153191432) (lf 10000375941)) (node (lf 1035923583015338118) (lf 954857688666898476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 138550143057966) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 129752774959212) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3506559) (lf 9076734923155465437220) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 7822131141761518780444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008921229187940496) (lf 7379562415175108132908) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896691) (lf 747682759824424974) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 12215148598) (lf 9076861061328427384936) (lf 14295408787)) (node (lf 1515577) (lf 7527172387765978988572) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 8265105211006091182126) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664527037) (lf 891803996086911014) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 1144019866924638272) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228243487) (lf 7084369466302363254814) (lf 4228243487) (lf 4228243487)) (node (lf 17248821465) (lf 900825483825446976) (lf 17248821465) (lf 17248821465)) (node (lf 3375389) (lf 127557845606504) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 972868788506902542) (lf 4765048839)) (node (lf 3020251149) (lf 864790094165835828) (lf 3020251149) (lf 3020251149)) (node (lf 13758980235) (lf 138550679928886) (lf 13758980235) (lf 13758980235)) (node (lf 15906726061) (lf 1130517864806744072) (lf 15906726061) (lf 15906726061))) (node (node (lf 43432789794827) (lf 105562780467235) (lf 9002902921859335503928) (lf 43432789794827)) (node (lf 93091568025198314593337380) (lf 139648446742556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 186922681647124) (lf 1008900880974069804) (lf 186922681647124) (lf 186922681647124)) (node (lf 134706483601589) (lf 140747891392526) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447049751) (lf 810742494416699427) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007679) (lf 9371954881531346681884) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 7896071253637961613364) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 1130512370469748792) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014031999119) (lf 1144037459110920259) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 9371810767442782191646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1144019866924728384) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 1130537662458789992) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3424565) (lf 1108019659154571380) (lf 90119)) (node (lf 417827) (lf 864777999537930270) (lf 417827) (lf 417827)) (node (lf 43435608825863) (lf 8265096195010743402526) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443547813) (lf 8265096218100487585864) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499207) (lf 3228009) (lf 140751985082388) (lf 110510650499207)) (node (lf 1433647) (lf 1144019868133081152) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 138552693194836) (lf 44535523139655) (lf 44535523139655)) (node (lf 13503516619794991923246) (lf 738675560435449868) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 79724190736521) (lf 85767142006812) (lf 1071975471858434118) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 8264925057125391384604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 7822239238048180518958) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 138003206029334) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 864790088797028387) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 7527046288075924013086) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 9298122882434240004148) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 1130531063107223622) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1153030365385375752) (lf 1335435)) (node (lf 1026919682161262724) (lf 14228258900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 117659287601196) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1135024762163740750) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 3375485) (lf 972868789983297572) (lf 24740957888523)) (node (lf 1071952929991475342) (lf 1144030863249358932) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 7084360466799689891884) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936145) (lf 1071941932861472780) (lf 17248936145) (lf 17248936145))) (node (node (lf 14161191059) (lf 86866653634590) (lf 1153055658985029712) (lf 14161191059)) (node (lf 100617327796375) (lf 7896026204447548293148) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 8265042160611307880494) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716105818168) (lf 1044925283906158628) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1777801) (lf 918839882200645667) (lf 1777801) (lf 1777801)) (node (lf 12684992669) (lf 9297942726354516951070) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 8265060179407863906358) (lf 17114587295) (lf 17114587295)) (node (lf 3293453) (lf 1130531063778312272) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3195219) (lf 7674584201973245181964) (lf 1220741)) (node (lf 3154485291) (lf 810743600102408238) (lf 3154485291) (lf 3154485291)) (node (lf 14027399305) (lf 109963242962996) (lf 14027399305) (lf 14027399305)) (node (lf 15906726091) (lf 1130481580922486792) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 1179683) (lf 140751985213476) (lf 95118293049477)) (node (lf 12282388627) (lf 9371657643955939688476) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 7896071249239915102252) (lf 5704933395) (lf 5704933395)) (node (lf 16577880243) (lf 936833944174329870) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 13422362659) (lf 9076897092324469669996) (lf 12147925125)) (node (lf 4362543157) (lf 918820091125661724) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905638600) (lf 9372080992216517935150) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9445872513899808129212) (lf 118758397141030) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478020865789331144716) (lf 1135019264605519907) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 7822239229252087496734) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 9298059838636526469184) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 130856380489838) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 1153030365788028942) (lf 13355786375)) (node (lf 7315234853) (lf 954862086713409588) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 116561118134336) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484325) (lf 1130531058946473992) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961448981879698046982) (lf 112159850332227) (lf 1044953873154637880) (lf 9961448981879698046982)) (node (lf 99517816152213) (lf 7084324429206577840156) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771155) (lf 8265105209906579554348) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705544077493) (lf 1130504671472320532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777044238822162438) (lf 963864884029186092) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 98966650126366) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 900818886755680308) (lf 2056403) (lf 2056403)) (node (lf 141304359002337) (lf 1044936279022436408) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1302673) (lf 774704907478728732) (lf 1302673) (lf 1302673)) (node (lf 14295867593) (lf 7896107270340352737310) (lf 14295867593) (lf 14295867593)) (node (lf 1876069) (lf 9371900858127027437632) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 140754334580840) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 140753998143606) (lf 286731)) (node (lf 1466531) (lf 954849992085504030) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 9298122870339612098590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 9298167929425630068808) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490069641) (lf 3244397) (lf 972867689532129302) (lf 13490069641)) (node (lf 3154436111) (lf 1008916277358231624) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556295) (lf 138553498501216) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 828747552983023628) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940559) (lf 1134992876326379548) (lf 9076861042636729712710) (lf 14026940559)) (node (lf 65424767508519) (lf 7084360458003596869660) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248573974) (lf 9371765740242601426990) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 135805189939383) (lf 1107970730551590934) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14563860629) (lf 954862082686738484) (lf 14563860629) (lf 14563860629)) (node (lf 4094074925) (lf 8264916051025648255006) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 7379562420672666271798) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 1130534361642156102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1153035862943596552) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 17046831230) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477224663142154248) (lf 98967723868206) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16577781927) (lf 8265105231896812109908) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 3473789) (lf 7674737337554715590692) (lf 42334217805837)) (node (lf 4362461229) (lf 6346391615862070296604) (lf 4362461229) (lf 4362461229)) (node (lf 14027432137) (lf 8264952087519248678956) (lf 14027432137) (lf 14027432137)) (node (lf 17248886993) (lf 1107970729880502284) (lf 17248886993) (lf 17248886993))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 1099005866923688040) (lf 1220629)) (node (lf 135802505322663) (lf 7379562406379015110684) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 7896125293534955274286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 1071946881670430756) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 963875879145439267) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 7379508364282998194206) (lf 1564735) (lf 1564735)) (node (lf 23623114846) (lf 8265096208204882935862) (lf 23623114846) (lf 23623114846)) (node (lf 3178773) (lf 1071971068778758224) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 8707800028486463782924) (lf 1543577607)) (node (lf 11611234443) (lf 918829991159496750) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 138550545711156) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234301610) (lf 738675560167014408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 94568939913260) (lf 1153035864956862502) (lf 6346382602072256233604)) (node (lf 31339638579237) (lf 100066027552796) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 7527172396562072010796) (lf 16309199059) (lf 16309199059)) (node (lf 8389566565) (lf 1044920335231418382) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136348821) (lf 15033172035) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 963856087936253980) (lf 12953526453) (lf 12953526453)) (node (lf 1007699) (lf 819754093462863924) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902529086) (lf 1062940781927301158) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636696838159) (lf 139646433083459) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325175) (lf 9371765731446508404766) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 7896125303430559924288) (lf 876611) (lf 876611)) (node (lf 3440927) (lf 17181638811) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 1062968268845580302) (lf 11208417415)) (node (lf 95119232770189) (lf 900819990696493110) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 13422411848) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484269) (lf 1130534357481406472) (lf 16980484269) (lf 16980484269))) (node (node (lf 96216999387275) (lf 117657408553027) (lf 140751985377336) (lf 96216999387275)) (node (lf 134702859493557) (lf 7822194192156302082076) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007239381) (lf 6715425586424339398702) (lf 134705007239381) (lf 134705007239381)) (node (lf 1103514964915290292) (lf 1062934734143586324) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429642899) (lf 810743593928343587) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 112160789856286) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 7896125296833490157620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249050849) (lf 1071957876786708536) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286289) (lf 864776900026302492) (lf 1286289) (lf 1286289)) (node (lf 14295834757) (lf 918821190637289502) (lf 14295834757) (lf 14295834757)) (node (lf 7852630117) (lf 9298167925027583557696) (lf 7852630117) (lf 7852630117)) (node (lf 3260715) (lf 1130537662727225452) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 6124958618387998687240) (lf 1106053)) (node (lf 10773348927599370608674) (lf 11543904300) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023044231) (lf 95669054717996) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 8265096220299510841420) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3309935) (lf 972891878788300822) (lf 2885804043)) (node (lf 61026049777679) (lf 954875280852942924) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 6715398563727063498796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485231) (lf 936833944040112140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936828446616682632) (lf 783715955963707422) (lf 1062968273274765392) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 8264952078723155656732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 7822284274044454305838) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1130504672546062372) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14563860617) (lf 864791188308672547) (lf 14563860617) (lf 14563860617)) (node (lf 8389107757) (lf 6715398556030482104350) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 7896071254737473241142) (lf 8523604047) (lf 8523604047)) (node (lf 3178761) (lf 1130538759688732742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 1153049057083326472) (lf 2483200005)) (node (lf 127005338427527) (lf 864785696119324716) (lf 127005338427527) (lf 127005338427527)) (node (lf 15638012103) (lf 112161863598126) (lf 15638012103) (lf 15638012103)) (node (lf 1621353597059760200) (lf 9298167937122211463254) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112709673787531) (lf 3383707) (lf 8560226089090658467876) (lf 112709673787531)) (node (lf 20401618990) (lf 7084261378811794538524) (lf 20401618990) (lf 20401618990)) (node (lf 15101206729) (lf 819749695416352812) (lf 15101206729) (lf 15101206729)) (node (lf 140753462198480) (lf 698140415144149006) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 46731190509573) (lf 12080021539) (lf 140753327816812) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 7896071240443822080028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1135002771931119662) (lf 14564384981) (lf 14564384981)) (node (lf 1711436586065756220) (lf 1107975678689460260) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1302683) (lf 1135012670153392192) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 7896017198347805163550) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 9298122883533751631926) (lf 15101305041) (lf 15101305041)) (node (lf 3162391) (lf 1107999867945271376) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 1108004264985149452) (lf 2617368583)) (node (lf 15771984011) (lf 1008901983707070510) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 112162400469046) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1130504670667014152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980775231620) (lf 98965710602275) (lf 140751985229862) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 10469621788) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771796639890) (lf 8265060173910305767468) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329300565) (lf 1130534357884059662) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 30238650327059) (lf 17046986878) (lf 30238650327059) (lf 30238650327059)) (node (lf 499739) (lf 8265096193911231774748) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 7379562419573154644020) (lf 1810635) (lf 1810635)) (node (lf 141304358953199) (lf 1130537658029604902) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960982613777399822) (lf 1008923970718318659) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 7822284265248361283614) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 954868679756595264) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 1130533264412213352) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3514795) (lf 972859992816402452) (lf 1122313)) (node (lf 130303739076749) (lf 1008906381753581622) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832771277) (lf 117661435084876) (lf 14832771277) (lf 14832771277)) (node (lf 130307497500845) (lf 1130538755527983112) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 711654507528044572) (lf 1153055657374416952) (lf 96217938911371)) (node (lf 103915996881045) (lf 9371720694350722990108) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482325) (lf 810743595673223214) (lf 16443482325) (lf 16443482325)) (node (lf 8523800663) (lf 140747891441684) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282159239) (lf 918829986596020270) (lf 12282159239) (lf 12282159239)) (node (lf 1466539) (lf 123155906297886) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 954862082686828596) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 1130538758749208632) (lf 3162371) (lf 3162371))) (node (node (lf 15100780689) (lf 954848892573876252) (lf 15100780689) (lf 15100780689)) (node (lf 15369674885) (lf 9298077834343338311710) (lf 15369674885) (lf 15369674885)) (node (lf 15906709733) (lf 7822338331533634011208) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 1130538762238869612) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3309875) (lf 1130538762373087342) (lf 90117)) (node (lf 303139) (lf 783713206245113886) (lf 303139) (lf 303139)) (node (lf 125358554316932) (lf 1134993975838097438) (lf 125358554316932) (lf 125358554316932)) (node (lf 1941733) (lf 1008916274136858696) (lf 1941733) (lf 1941733))) (node (node (lf 145140366778374) (lf 3424613) (lf 1044953870738718740) (lf 145140366778374)) (node (lf 1062952877763674252) (lf 105562780581952) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832738445) (lf 16912449614) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291535) (lf 698139315498287116) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 783713206245908618) (lf 819740898585133084) (lf 1153035867104346182) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 7527055294175667142684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 9371756733043346669614) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 891797948437413910) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 1135002774548742190) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 6715389548831227346974) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 7896161325630509187124) (lf 14832738461) (lf 14832738461)) (node (lf 3260675) (lf 118760544624710) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204359) (lf 3522881) (lf 1153022668803866632) (lf 1204359)) (node (lf 125906229436549) (lf 13422952520) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200121478) (lf 112161729380396) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577798375) (lf 9371954907919625748556) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3449251) (lf 140751985098774) (lf 13624270987)) (node (lf 131403384938639) (lf 138548129792078) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 8264925065921484406828) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960209) (lf 1130531059214909452) (lf 16040960209) (lf 16040960209))) (node (node (lf 3422740499) (lf 864777994168983582) (lf 1153049061915164752) (lf 3422740499)) (node (lf 101717107859607) (lf 7527091322972686172188) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 7527172397661583638574) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986815033) (lf 118758262923300) (lf 7986815033) (lf 7986815033))) (node (node (lf 14563844233) (lf 1135007169977434147) (lf 14563844233) (lf 14563844233)) (node (lf 12685058221) (lf 7822203200455068467230) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 8265042165009354391606) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 118761215451216) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 1153056753664835592) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1008900884195442732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 139649654702126) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 698134917183275016) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293082253) (lf 3539327) (lf 1153035864822644772) (lf 95118293082253)) (node (lf 12282405043) (lf 7895918118056491204636) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 7527136367765052981292) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1130494775464869902) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 12214362166) (lf 1153055660595642472) (lf 117110136283283)) (node (lf 35737953558581) (lf 900805692616146972) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272277) (lf 9298122879135705120814) (lf 15101272277) (lf 15101272277)) (node (lf 9445872513900345131228) (lf 1130512369261789222) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1279038238836817932) (lf 954873077803057219) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341871) (lf 7379517371482252951582) (lf 8523341871) (lf 8523341871)) (node (lf 17248821457) (lf 7822320312737077985344) (lf 17248821457) (lf 17248821457)) (node (lf 3391773) (lf 138004280311912) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 1153012773601722382) (lf 9597689991)) (node (lf 7315234859) (lf 900818891184865332) (lf 7315234859) (lf 7315234859)) (node (lf 15772246155) (lf 139650191573046) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 118757658787848) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603750407) (lf 105564056191040) (lf 1153030368606601272) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 6420241642551826022428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650685304852) (lf 1135001672419491884) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139104664461525) (lf 140754333843470) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256632915856606773254) (lf 864785690750451747) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 417835) (lf 9372080982320913285148) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 8265006135112823734324) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 936849887965347896) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140077751713934) (lf 1144052852273938499) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 7527172388865490616350) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 7896161332227578953792) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 1108013062084804712) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155655) (lf 3506485) (lf 1130538762775740532) (lf 155655)) (node (lf 1351843) (lf 900806796556959774) (lf 1351843) (lf 1351843)) (node (lf 56630687948871) (lf 9298113863140357341214) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876133) (lf 9298113886230101524552) (lf 1876133) (lf 1876133))) (node (node (lf 13490004103) (lf 3309929) (lf 9076861015148939018260) (lf 13490004103)) (node (lf 3154468903) (lf 918844284810657864) (lf 3154468903) (lf 3154468903)) (node (lf 61028331806791) (lf 139652204838996) (lf 61028331806791) (lf 61028331806791)) (node (lf 13503584176538449985582) (lf 1130493675819008012) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9731956877) (lf 954848888547205148) (lf 1098997069622706246) (lf 9731956877)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 7896026214343152943150) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310323415) (lf 1044920335768289302) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145159) (lf 864790088998453300) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 774706002561171486) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 9298167918430513791028) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 1062958374113345606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 729663413244969092) (lf 3227975) (lf 972891877848776712) (lf 729663413244969092)) (node (lf 8412526040113556504708) (lf 14362476630) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 123156845821996) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1144031961552699470) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 3391869) (lf 8781397866791225835556) (lf 42333143932939)) (node (lf 1071961176664260750) (lf 1144037460319125600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513254010252525640) (lf 7527082324569524437036) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17248919785) (lf 1130534357749841932) (lf 17248919785) (lf 17248919785))) (node (node (lf 12013723795) (lf 954849988058832926) (lf 1153056758496673872) (lf 12013723795)) (node (lf 135801968418983) (lf 8264961085922410414108) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 9298059828740921819182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024123) (lf 1130531060825522212) (lf 1024123) (lf 1024123))) (node (node (lf 1777849) (lf 105558351282211) (lf 1777849) (lf 1777849)) (node (lf 16980091053) (lf 9371729702649489375262) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 9371864823832450269238) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 1062963871671484496) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3277139) (lf 972867688861040652) (lf 1351813)) (node (lf 3154468875) (lf 819750799357165614) (lf 3154468875) (lf 3154468875)) (node (lf 15638143177) (lf 112162266251316) (lf 15638143177) (lf 15638143177)) (node (lf 15906726059) (lf 698139315229851656) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093893) (lf 1335440) (lf 9076861023945032040484) (lf 112710479093893)) (node (lf 16308953267) (lf 94568469331996) (lf 16308953267) (lf 16308953267)) (node (lf 5839151123) (lf 8265006130714777223212) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056519836713138) (lf 1130517865209397262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 13422362691) (lf 1153056760375722092) (lf 14295408773)) (node (lf 106115288719541) (lf 8265060165114212745244) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 7084369478396991160372) (lf 778323) (lf 778323)) (node (lf 9335178535360133824700) (lf 138003206160422) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537312397) (lf 116553870327875) (lf 10537312397) (lf 10537312397)) (node (lf 17114341567) (lf 7896026205547059920926) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 9371846814931498893376) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 138005085618292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 972891878251429902) (lf 10134610055)) (node (lf 7315234829) (lf 1135006071808557108) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 123158187999296) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676941) (lf 1062934733338279944) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105863866925062) (lf 9664315427) (lf 1062968271664152632) (lf 9961593105863866925062)) (node (lf 134702322573477) (lf 7379472334386467536924) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416787) (lf 9298167914032467279916) (lf 16443416787) (lf 16443416787)) (node (lf 1135041812513980628) (lf 1130512368053829652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256777044239291965446) (lf 1008900880973979692) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548459) (lf 100066161770526) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 8265042163909842763828) (lf 1728667) (lf 1728667)) (node (lf 141304359002305) (lf 1130531062167699512) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1581215) (lf 783712106733486108) (lf 1581215) (lf 1581215)) (node (lf 15369609417) (lf 8265042151815214858270) (lf 15369609417) (lf 15369609417)) (node (lf 7315726437) (lf 8265105220901695832128) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 1071986464089030764) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 140754334695542) (lf 548875)) (node (lf 1351717) (lf 1008893187614048286) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371909846634584522782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 9372081006510169096264) (lf 7047274567) (lf 7047274567))) (node (node (lf 900799099506311300) (lf 3309933) (lf 972868789043773462) (lf 900799099506311300)) (node (lf 7449468967) (lf 1135017066924834888) (lf 7449468967) (lf 7449468967)) (node (lf 43435743043599) (lf 139653010145376) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718439) (lf 1130504670935449612) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731940489) (lf 1144000075715338268) (lf 1153051260267364422) (lf 9731940489)) (node (lf 65424767508503) (lf 7527082315773431414812) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 7379562416274619760686) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280365782) (lf 140754333909014) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1237129) (lf 963869282075697204) (lf 1237129) (lf 1237129)) (node (lf 4094074909) (lf 9297933719155262193694) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 7527136373262611120182) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 1098987171132375110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 1044953869933412360) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 783720902826508332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1477237857751474184) (lf 100067235512366) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 15503777959) (lf 9298167936022699835476) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997285959254020) (lf 3506557) (lf 972886382169604132) (lf 9887652997285959254020)) (node (lf 167130062766124) (lf 6420178592157042720796) (lf 167130062766124) (lf 167130062766124)) (node (lf 114912724066449) (lf 9297969755648862617644) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153052362330144976) (lf 1130538755796418572) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 29139004465171) (lf 1144001175226966046) (lf 1108013066178445416) (lf 29139004465171)) (node (lf 135801968320663) (lf 7527136358968959959068) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 8265060175009817395246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 1130534359360454692) (lf 2056435) (lf 2056435))) (node (node (lf 237595) (lf 963875879145463872) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 7527082316872943042590) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818512) (lf 9298113876334496874550) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277077) (lf 1130534362313244752) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 1044953870201847820) (lf 2617319431)) (node (lf 15772000427) (lf 95667175931950) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 139650057355316) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 1130493675550572552) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 94567664214060) (lf 1044953871946678310) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 105563585773596) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 900814488709169196) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 1130531059349127182) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 16912769148) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532897460) (lf 1008892084881047580) (lf 105565532897460) (lf 105565532897460)) (node (lf 12765696389844098957338) (lf 7896026217641687826484) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 14093884496544902398014) (lf 1130533259983028262) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551816850382935736334) (lf 963886874261880899) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 7379562407478526738462) (lf 12819226783) (lf 12819226783)) (node (lf 942147) (lf 8265060184905422045248) (lf 942147) (lf 942147)) (node (lf 3473695) (lf 17181638779) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 1071975468100337678) (lf 13355901063)) (node (lf 130303739125925) (lf 918834389206007862) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432139) (lf 123158724870216) (lf 14027432139) (lf 14027432139)) (node (lf 15906480301) (lf 1098963530357309448) (lf 15906480301) (lf 15906480301))) (node (node (lf 87420906365063) (lf 123154966773827) (lf 1153049060304551992) (lf 87420906365063)) (node (lf 101716973625493) (lf 7895981168451274506268) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449557) (lf 7084360467899201519662) (lf 16443449557) (lf 16443449557)) (node (lf 1135041811574325428) (lf 1130533258775068692) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10671546503) (lf 819750793317302307) (lf 10671546503) (lf 10671546503)) (node (lf 1564843) (lf 10603839518) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 8265060178308352278580) (lf 15101305045) (lf 15101305045)) (node (lf 17249050817) (lf 1130534360702631992) (lf 17249050817) (lf 17249050817))) (node (node (lf 1581213) (lf 900805697045331996) (lf 1581213) (lf 1581213)) (node (lf 15369674957) (lf 7822338308443889827870) (lf 15369674957) (lf 15369674957)) (node (lf 7315693605) (lf 9371954901322555981888) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 1108015258624950299) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 8707538817509052563464) (lf 1138821)) (node (lf 10773348923200854310916) (lf 11678122030) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126458200129735) (lf 98967589650476) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986798663) (lf 9371900864724097204300) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3342703) (lf 1153035863883120662) (lf 9597722763)) (node (lf 96218744414351) (lf 1135019265948090444) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 7084333445201925619756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452463) (lf 1130517865075179532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 783713201077731358) (lf 1071975472529522768) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 9297969746852769595420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 7896071250339426730030) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050110474928310) (lf 891802896575283236) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14564139159) (lf 864791188510081078) (lf 14564139159) (lf 14564139159)) (node (lf 8389107741) (lf 7084333437505344225310) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 8265006136212335362102) (lf 6375989279) (lf 6375989279)) (node (lf 3211529) (lf 140750777180230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9003074032256896827400) (lf 9463472261)) (node (lf 127005875298439) (lf 900814493138354220) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512009) (lf 11677581358) (lf 13490512009) (lf 13490512009)) (node (lf 15638257865) (lf 9371954913417183887446) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049483) (lf 3408255) (lf 8707800041680603316260) (lf 95118293049483)) (node (lf 20401618988) (lf 7379409283991684235292) (lf 20401618988) (lf 20401618988)) (node (lf 123709085524113) (lf 8264961094718503436332) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753462165712) (lf 1130485979371716622) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 46732801187861) (lf 12080930868) (lf 1108019663248212084) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 8265006121918684200988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 8265096203806836424750) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436586065690684) (lf 140748495478820) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269907) (lf 1135012667535679552) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 8264952079822667284510) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 9371954895824997842998) (lf 17248821469) (lf 17248821469)) (node (lf 3211543) (lf 1130538760359821392) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 140751985016844) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 1135002773273673774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 116560447045686) (lf 5302231115) (lf 5302231115)) (node (lf 13429720636300764741676) (lf 891797947497889800) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046286980976582788) (lf 98965710725172) (lf 9076861025044543668262) (lf 7527046286980976582788)) (node (lf 64325255864357) (lf 116558702215196) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 9298077842039919706156) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1098963530759962638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836371475) (lf 783720896249823267) (lf 47830836371475) (lf 47830836371475)) (node (lf 1007677) (lf 8265105201110486532124) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 7527136372163099492404) (lf 2056413) (lf 2056413)) (node (lf 141304358953183) (lf 1107976778201088038) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 86441664369572064459407374) (lf 1135024762163740739) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592313) (lf 7896071241543333707806) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 963875879145553984) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 1071984265065775208) (lf 3195173) (lf 3195173)))) (node (node (node (lf 145136138895364) (lf 3539297) (lf 7674584206371291693076) (lf 145136138895364)) (node (lf 130304812884109) (lf 1135007171320184886) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906513101) (lf 123158993305676) (lf 15906513101) (lf 15906513101)) (node (lf 139104127393965) (lf 140747891343368) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911367) (lf 10940022812) (lf 1153056756886061112) (lf 96217938911367)) (node (lf 134702859460773) (lf 6641611578635998052380) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832803989) (lf 7822230230848925761582) (lf 14832803989) (lf 14832803989)) (node (lf 8523800631) (lf 140754333892628) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429642887) (lf 95662746656814) (lf 14429642887) (lf 14429642887)) (node (lf 1466523) (lf 138549069316126) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 963869282075787316) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 140749837393976) (lf 3187075) (lf 3187075))) (node (node (lf 1581201) (lf 1134992877669023772) (lf 1581201) (lf 1581201)) (node (lf 125358554317000) (lf 9371864810638310735902) (lf 125358554317000) (lf 125358554317000)) (node (lf 16443580645) (lf 8265060189303468556360) (lf 16443580645) (lf 16443580645)) (node (lf 3309873) (lf 140753327317100) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 140753461534830) (lf 155653)) (node (lf 319523) (lf 810734804009386014) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1144001175227056158) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1135017065582280776) (lf 15906676901) (lf 15906676901))) (node (node (lf 145140366778372) (lf 3178857) (lf 1062968269248233492) (lf 145140366778372)) (node (lf 8707709974640019669132) (lf 954868683783176256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480269) (lf 17046683726) (lf 15906480269) (lf 15906480269)) (node (lf 69826438094895) (lf 1130484879725854732) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 783713206245908614) (lf 864780749122306076) (lf 1044953874094161990) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 783712102304301084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 7084369475098456277038) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421719) (lf 1130512368188047382) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 1144009971319816227) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 7084324430306089467934) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 8265096207105371308084) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 138003206422598) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3547567) (lf 7674737322161552801800) (lf 1335431)) (node (lf 810742502000967812) (lf 13691387980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 11543363628) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1008922871206674510) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 9076861016248450646038) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 139647641436238) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 9371729710346070769708) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248936169) (lf 1062934733606715404) (lf 17248936169) (lf 17248936169))) (node (node (lf 5570224147) (lf 864780749256523806) (lf 9076861048134287851600) (lf 5570224147)) (node (lf 135802102669479) (lf 819740899323330588) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 900815588220796974) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852597305) (lf 118758262661156) (lf 7852597305) (lf 7852597305))) (node (node (lf 14564139157) (lf 1135007169977540662) (lf 14564139157) (lf 14564139157)) (node (lf 12685058205) (lf 7895990176750040891422) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 9298059833138968330294) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 138003206504528) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3244369) (lf 972858892767887372) (lf 1155205)) (node (lf 8486322024707295297670) (lf 1135001673762045996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564335817) (lf 100067638165556) (lf 14564335817) (lf 14564335817)) (node (lf 7449960491) (lf 1130480481410842632) (lf 7449960491) (lf 7449960491))) (node (node (lf 112710479126669) (lf 85771571191836) (lf 1044953871812460580) (lf 112710479126669)) (node (lf 12148170899) (lf 8264852999531353325596) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 864785691690139692) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 891797947900542990) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147990677) (lf 12886237248) (lf 1153056760107286632) (lf 12147990677)) (node (lf 3825655861) (lf 8265042150715703230492) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 9298167915131978907694) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345131196) (lf 936839992360697894) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1279055281468424212) (lf 1144024264971190339) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8523341855) (lf 7527091324072197799966) (lf 8523341855) (lf 8523341855)) (node (lf 9445746397716005191888) (lf 7896107289032050409536) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440925) (lf 129756868862060) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 1153022669206519822) (lf 10134560903)) (node (lf 59926403964941) (lf 918833289694380084) (lf 59926403964941) (lf 59926403964941)) (node (lf 128656552321162) (lf 109964048269376) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104127639725) (lf 138003205914632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43432789794823) (lf 105562780491840) (lf 972891881070002232) (lf 43432789794823)) (node (lf 101716973740197) (lf 6641602571436743295004) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287650685304852) (lf 1144008871808450604) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139104664461493) (lf 738675560972320788) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777031044682629126) (lf 94563235029036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 94905178124558540946620442) (lf 94568603549726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 9298023803242437673012) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 1130517868027969592) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302685) (lf 711654512695427100) (lf 1302685) (lf 1302685)) (node (lf 614467) (lf 900806792127774750) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 8265096213702441074752) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 1130538761970434152) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3522869) (lf 140753864188020) (lf 548871)) (node (lf 1368227) (lf 918821195066474526) (lf 1368227) (lf 1368227)) (node (lf 47834057990151) (lf 9371900839435329765406) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 8265105225299742343240) (lf 1892455) (lf 1892455))) (node (node (lf 9731907717) (lf 3342697) (lf 1153055654958497812) (lf 9731907717)) (node (lf 3154468879) (lf 109960827093064) (lf 3154468879) (lf 3154468879)) (node (lf 44535523106831) (lf 123159664394326) (lf 44535523106831) (lf 44535523106831)) (node (lf 13503584176538181550126) (lf 747682759690207244) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 114908697059469) (lf 963856087936163868) (lf 140751985492038) (lf 114908697059469)) (node (lf 31339772796951) (lf 9371729701549977747484) (lf 31339772796951) (lf 31339772796951)) (node (lf 12617996332616565440534) (lf 8264961095818015064110) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323383) (lf 1062934734277804054) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026205551422750854) (lf 918833285130780707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 7822194193255813709854) (lf 4362575901) (lf 4362575901)) (node (lf 6510338127) (lf 9371954894725486215220) (lf 6510338127) (lf 6510338127)) (node (lf 3416479) (lf 1130533262130511942) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3260743) (lf 8707800026287440527368) (lf 1089541)) (node (lf 1368103) (lf 15033565280) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 138550008840236) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1144037459110920270) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888517) (lf 3416479) (lf 1153012775078117412) (lf 24740957888517)) (node (lf 1071961176664227982) (lf 1144052853481914492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791060552) (lf 810742496161595436) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906709713) (lf 1098963530625744908) (lf 15906709713) (lf 15906709713))) (node (node (lf 14161207443) (lf 963857187447791646) (lf 1062977069904658536) (lf 14161207443)) (node (lf 135801968418967) (lf 9297978754052024352796) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 9371846805035894243374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 1062939682415673380) (lf 1040507) (lf 1040507))) (node (node (lf 14564139145) (lf 105558351306816) (lf 14564139145) (lf 14564139145)) (node (lf 16980091037) (lf 6715425577628246376478) (lf 16980091037) (lf 16980091037)) (node (lf 193520556818512) (lf 1008906378532208694) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211535) (lf 1130533262801600592) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3342675) (lf 972878683977482252) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 864786795630952494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270217) (lf 116560312827956) (lf 14564270217) (lf 14564270217)) (node (lf 16040943819) (lf 698140414741495816) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 1179715) (lf 972878685722312742) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 9298023798844391161900) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 118757658837006) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 1335374) (lf 1153056760912593012) (lf 14295670933)) (node (lf 12416639157) (lf 9298077833243826683932) (lf 12416639157) (lf 12416639157)) (node (lf 778267) (lf 7379517383576880857140) (lf 778267) (lf 778267)) (node (lf 2089087) (lf 1044926383417786406) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 117653516173379) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 8264961087021922041886) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 918839882334961728) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 135254427000950) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 1153035863346249742) (lf 11208351879)) (node (lf 59926403915789) (lf 1144013271063314484) (lf 59926403915789) (lf 59926403915789)) (node (lf 1495254455284244554) (lf 138551351017536) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 15906676909) (lf 1130533257969762312) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593105864873598986) (lf 9664315459) (lf 1098997068683182136) (lf 9961593105864873598986)) (node (lf 134702322573461) (lf 7527046286976412385308) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916693) (lf 9371954890327439704108) (lf 14295916693) (lf 14295916693)) (node (lf 1135041812513980596) (lf 138003206012948) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546515) (lf 1135001672419213347) (lf 10671546515) (lf 10671546515)) (node (lf 1548443) (lf 105563719991326) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 9298059832039456702516) (lf 2056395) (lf 2056395)) (node (lf 17249067233) (lf 1062950677531951160) (lf 17249067233) (lf 17249067233))) (node (node (lf 1843359) (lf 810733704497758236) (lf 1843359) (lf 1843359)) (node (lf 13758963845) (lf 9298059819944828796958) (lf 13758963845) (lf 13758963845)) (node (lf 7852597349) (lf 9298122889031309770816) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 1130534364192292972) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 972854494452875272) (lf 548883)) (node (lf 55528357404677) (lf 1134993977180651550) (lf 55528357404677) (lf 55528357404677)) (node (lf 127008023060679) (lf 9371954882630858309662) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1135019264605536332) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3162479) (lf 972878684648570902) (lf 1138699)) (node (lf 7449468943) (lf 1144024266179592264) (lf 7449468943) (lf 7449468943)) (node (lf 61028197556239) (lf 139654889193596) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040911023) (lf 891797947766325260) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 10940039198) (lf 1153056757825585222) (lf 14026940557)) (node (lf 65424633258007) (lf 810733700068573212) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610110881991) (lf 7527136368864564609070) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280365750) (lf 747687708499165220) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1515671) (lf 1135006070465912884) (lf 1515671) (lf 1515671)) (node (lf 8389107765) (lf 9371720695450234617886) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 864791189248278582) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 1130537660177088582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1062968268442927112) (lf 1409392645)) (node (lf 100617059360903) (lf 810742500590780460) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399367) (lf 105564793733166) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266164902) (lf 9371954912317672259668) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 1153030367264423972) (lf 9887797121270128132100)) (node (lf 20401471532) (lf 6641539521041959993372) (lf 20401471532) (lf 20401471532)) (node (lf 15101206733) (lf 9371756731943835041836) (lf 15101206733) (lf 15101206733)) (node (lf 140753462198504) (lf 140747891376140) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 46731190509587) (lf 11544059948) (lf 140753059381352) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 864776895597117468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 9371864819434403758126) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 1098968479434702884) (lf 2056427) (lf 2056427))) (node (node (lf 253979) (lf 1008911876090257472) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 810734799580200990) (lf 4362592303) (lf 4362592303)) (node (lf 23623114832) (lf 9371900852629469298742) (lf 23623114832) (lf 23623114832)) (node (lf 3293461) (lf 1098992668690514000) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 1062968268711362572) (lf 4764803079)) (node (lf 11745452171) (lf 954858788178526254) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 105565330604086) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 747682759421771784) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046280383705464964) (lf 95668451541038) (lf 1062968270456193062) (lf 7527046280383705464964)) (node (lf 64325255864371) (lf 109961632350236) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 8265042159511796252716) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 1062934733740933134) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957683957892) (lf 16912449603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516157) (lf 1134992876326469660) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 8264961099116549947444) (lf 1827037) (lf 1827037)) (node (lf 14093884496544365527102) (lf 1071947981182058534) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960965571011592206) (lf 1135023662652096579) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325167) (lf 7527136360068471586846) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 9298077853035035983936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 17181925592) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 9076861011850404134926) (lf 13356032135)) (node (lf 103915460010125) (lf 100065222443062) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480331) (lf 138551887888456) (lf 15906480331) (lf 15906480331)) (node (lf 139104127590605) (lf 1130537656016338952) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387271) (lf 138548129792067) (lf 9076861034940148318264) (lf 96216999387271)) (node (lf 134702591025317) (lf 8264916049926136627228) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368533) (lf 7379508373079091216430) (lf 14564368533) (lf 14564368533)) (node (lf 2023543) (lf 1071941933398343700) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 864786790262095907) (lf 12282224791) (lf 12282224791)) (node (lf 1564827) (lf 116558836432926) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 9298077846437966217268) (lf 15101305037) (lf 15101305037)) (node (lf 17248821441) (lf 1130537659237564472) (lf 17248821441) (lf 17248821441))) (node (node (lf 1843357) (lf 918820095554846748) (lf 1843357) (lf 1843357)) (node (lf 14295867525) (lf 7896125284738862252062) (lf 14295867525) (lf 14295867525)) (node (lf 7852564517) (lf 9372081002112122585152) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 1108015261108060268) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7674584199774221926408) (lf 1204357)) (node (lf 10773348927598900822020) (lf 12080775220) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117661167575174) (lf 100067101294636) (lf 117661167575174) (lf 117661167575174)) (node (lf 7986798631) (lf 8265105227498765598796) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3482023) (lf 1044953870872936470) (lf 11476770955)) (node (lf 131403384971431) (lf 1144026465202847820) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 7527055302971760164908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983726) (lf 118757658820620) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 810734797835231262) (lf 1098997070293794896) (lf 1543675923)) (node (lf 101717107957927) (lf 9371756723147742019612) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 8265006131814288850990) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 1130512369127571492) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1220745) (lf 954863182198366262) (lf 1220745) (lf 1220745)) (node (lf 12953559221) (lf 7379481342685233922078) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 9298023804341949300790) (lf 8523603999) (lf 8523603999)) (node (lf 3227913) (lf 140750776918086) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 9076861008551869251592) (lf 11074084997)) (node (lf 819750800901554310) (lf 918828891647868972) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013063) (lf 117659421818926) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241481) (lf 9372081019704308629600) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835723) (lf 3441023) (lf 8781587017975575740452) (lf 112711552835723)) (node (lf 1466419) (lf 7526983236581629083676) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 9297978762848117375020) (lf 14027399313) (lf 14027399313)) (node (lf 140753327947984) (lf 738675560569667598) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10182981059645083369476) (lf 12080144436) (lf 140753864687732) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 9298113871936450363438) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 140754334023716) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269899) (lf 1144019866924613667) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 9297969747952281223198) (lf 4228309023) (lf 4228309023)) (node (lf 141302345441489) (lf 9372080996614564446262) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277079) (lf 140751448268880) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 9076861010750892507148) (lf 2617434119)) (node (lf 1417261) (lf 1144009972528431150) (lf 1417261) (lf 1417261)) (node (lf 7181295691) (lf 117659958689846) (lf 7181295691) (lf 7181295691)) (node (lf 16980484331) (lf 1130512367248523272) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 100065222246435) (lf 1153052357631524902) (lf 1171471)) (node (lf 64325255864341) (lf 123155772080156) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 954857684640317484) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 1107970730014720014) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832446984211) (lf 783720904101576748) (lf 47832446984211) (lf 47832446984211)) (node (lf 516147) (lf 9298122869240100470812) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 864790089736650804) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106334) (lf 1130538757541249062) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671546511) (lf 1144031961552699459) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 8265006123018195828766) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1008911876090347584) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 1130534363923857512) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188989884648439812) (lf 3162467) (lf 972868788909555732) (lf 1188989884648439812)) (node (lf 846771849111306380) (lf 1144014370574942262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432077) (lf 139651667968076) (lf 14027432077) (lf 14027432077)) (node (lf 9298226494919463764140) (lf 140746616168456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6420178585566483398790) (lf 783712100156727324) (lf 972891882009526342) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 6715398554930970476572) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 7896017207143898185774) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 738675561106538518) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 1008901980485435427) (lf 14429905047) (lf 14429905047)) (node (lf 2056371) (lf 139648580960286) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1008905279020580916) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 140754334187576) (lf 3195139) (lf 3195139))) (node (node (lf 1843345) (lf 1144000076923781148) (lf 1843345) (lf 1843345)) (node (lf 116561924391044) (lf 954849988058923038) (lf 116561924391044) (lf 116561924391044)) (node (lf 1908965) (lf 9371864833728054919240) (lf 1908965) (lf 1908965)) (node (lf 3162419) (lf 1099009161364930670) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 140754334629998) (lf 548869)) (node (lf 352291) (lf 819742003264143390) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 7896161313535881281566) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007269) (lf 1144024264971239496) (lf 2007269) (lf 2007269))) (node (node (lf 9731907719) (lf 3211625) (lf 1098997066267262996) (lf 9731907719)) (node (lf 1062952877763625100) (lf 1135012668878323776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 123159530176596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538450182190) (lf 698140415009931276) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 783713206178758790) (lf 864776894858919964) (lf 1062968272603676742) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 7895990175650529263644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 819750794927980590) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421687) (lf 936833944711200790) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 819754092724666420) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 7379472335485979164702) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 8265105214304626065460) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3318163) (lf 1044943975603830854) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3162439) (lf 972886380290555912) (lf 1204363)) (node (lf 1026915284114751620) (lf 1179726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 116559775957036) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1008923970718318670) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3219847) (lf 7674593222366639472676) (lf 1155085)) (node (lf 1071961176664260774) (lf 1135023663994601556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412361) (lf 6715425585324827770924) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040927441) (lf 1130533258238197772) (lf 16040927441) (lf 16040927441))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 1153051260938453072) (lf 12013707411)) (node (lf 135802102669463) (lf 7822239228152575868956) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 7822320302841473335342) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 138003206144036) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1515657) (lf 1144014369366499382) (lf 1515657) (lf 1515657)) (node (lf 16980091061) (lf 8264925058224903012382) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 9371846809433940754486) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 1044949473161969744) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 972859992279531532) (lf 11074183301)) (node (lf 1400875) (lf 1144008873016803372) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 105565196386356) (lf 15638077641) (lf 15638077641)) (node (lf 16040960235) (lf 698136016694919176) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 86871082819614) (lf 1062968270321975332) (lf 112711552868493)) (node (lf 16308936883) (lf 9297870667660967264284) (lf 16308936883) (lf 16308936883)) (node (lf 7718215763) (lf 7822284272944942678060) (lf 7718215763) (lf 7718215763)) (node (lf 16577880275) (lf 1130512367651176462) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 12885450816) (lf 9076870070726705397868) (lf 14295474325)) (node (lf 4362543159) (lf 9371846795140289593372) (lf 4362543159) (lf 4362543159)) (node (lf 15101272265) (lf 9371954891426951331886) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345000124) (lf 1130517866820010022) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1279055281468424204) (lf 963882476215304259) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953575607) (lf 819741998834958366) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 8265042170506912530496) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 138004548747372) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 972886380693209102) (lf 11208302727)) (node (lf 3020201997) (lf 98965710815284) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 12885540928) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1044920334828765192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863667727) (lf 109960827043907) (lf 1153035866164822072) (lf 43433863667727)) (node (lf 134702591025331) (lf 6715389547731715719196) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564368595) (lf 8265096202707324796972) (lf 14564368595) (lf 14564368595)) (node (lf 139104664330421) (lf 1130493676355878932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044239291965458) (lf 954857684640227372) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564861) (lf 95668115193886) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 9371810779537410097204) (lf 1728715) (lf 1728715)) (node (lf 17249067261) (lf 138003206307896) (lf 17249067261) (lf 17249067261))) (node (node (lf 12953313437) (lf 10470162460) (lf 12953313437) (lf 12953313437)) (node (lf 680003) (lf 7822320294045380313118) (lf 680003) (lf 680003)) (node (lf 1089999768121016482) (lf 9298113881832055013440) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3227943) (lf 140753058881640) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 140754334679156) (lf 155659)) (node (lf 1400995) (lf 86871082909726) (lf 1400995) (lf 1400995)) (node (lf 98530627489893313900199942) (lf 8265105202209998159902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944167) (lf 9298122893429356281928) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004101) (lf 3178861) (lf 7674584207470803320854) (lf 13490004101)) (node (lf 7449468971) (lf 954873081829687368) (lf 7449468971) (lf 7449468971)) (node (lf 61028331806735) (lf 139652339056726) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718443) (lf 1130494775330652172) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956873) (lf 1008892084880957468) (lf 1153049061244076102) (lf 9731956873)) (node (lf 31339772698647) (lf 6715425576528734748700) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 9297978763947629002798) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310192311) (lf 1071941933532561430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237141) (lf 98961281540148) (lf 1237141) (lf 1237141)) (node (lf 8389140541) (lf 7895981169550786134046) (lf 8389140541) (lf 8389140541)) (node (lf 8523620447) (lf 9372080995515052818484) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 1071965573368102982) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3293511) (lf 8781587002582412951560) (lf 872488965)) (node (lf 10846928735012479320070) (lf 16912613500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477237857751474246) (lf 139649520484396) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16577781959) (lf 1144052852273938510) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932933) (lf 3441021) (lf 7674674287159932289060) (lf 42333143932933)) (node (lf 8781505959233624260750) (lf 86871887822876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556937) (lf 7822230229749414133804) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248919761) (lf 1130537656284774412) (lf 17248919761) (lf 17248919761))) (node (node (lf 7748434236364146507923) (lf 1134993975838007326) (lf 1071984269159415912) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 9371765730346996776988) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 918829986730311726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 1130533259848810532) (lf 2072827) (lf 2072827))) (node (node (lf 972878684649324680) (lf 954868679756505152) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9298023808193998979228) (lf 7084360459103108497438) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 193520556818512) (lf 1135007169977630774) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244303) (lf 1071971070926241872) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 972891878117212172) (lf 1006706695)) (node (lf 11745468587) (lf 900815592649981998) (lf 11745468587) (lf 11745468587)) (node (lf 15638012041) (lf 123157382692916) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 1130485978969063432) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 94567664025635) (lf 972886382303821862) (lf 112711552966797)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 9371810775139363586092) (lf 14430150867) (lf 14430150867)) (node (lf 8389566579) (lf 138003205963790) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108525670533) (lf 15033172003) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 9371864809538799108124) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 7527091336166825705524) (lf 680011) (lf 680011)) (node (lf 14093884496544902529118) (lf 1130531060959739942) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 138546787237955) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 9297978755151535980574) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 7822338327135587500096) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 138005219836022) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 1044953870336065550) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 864791193677463606) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1495239061920104460) (lf 139650862661696) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16980484301) (lf 1071941932593037320) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593105864873598982) (lf 116557896908867) (lf 1108004267937939512) (lf 9961593105864873598982)) (node (lf 103916265447589) (lf 774704903049543708) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836821) (lf 9372080991117006307372) (lf 14832836821) (lf 14832836821)) (node (lf 1135041812513849524) (lf 1044920335634071572) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282159251) (lf 1144008871808172067) (lf 12282159251) (lf 12282159251)) (node (lf 2056381) (lf 109961766567966) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 7822338320538517733428) (lf 1663131) (lf 1663131)) (node (lf 17249067201) (lf 1130533261190987832) (lf 17249067201) (lf 17249067201))) (node (node (lf 15100797073) (lf 819740903752515612) (lf 15100797073) (lf 15100797073)) (node (lf 15369674953) (lf 9371846796239801221150) (lf 15369674953) (lf 15369674953)) (node (lf 7047258149) (lf 9371909865326282195008) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 1099008061853302892) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 8707493781512778776584) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 1144001176435408926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118210990497927) (lf 9372080983420424912926) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1144026463994495052) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3285391) (lf 972886381230080022) (lf 1006739467)) (node (lf 61026049810471) (lf 112159850348620) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 6641611587432091074604) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718383) (lf 1130512367516958732) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940553) (lf 783713199668355102) (lf 1044953874765250640) (lf 14026940553)) (node (lf 65424633159703) (lf 7822230220953321111580) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 864786791201767470) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280234678) (lf 1130494776941264932) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1777815) (lf 1144013269854871604) (lf 1777815) (lf 1777815)) (node (lf 4094009373) (lf 6641611579735509680158) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 7822284278442500816950) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 1107994370387132486) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 140751984984072) (lf 2483134469)) (node (lf 127005875364007) (lf 819749699845537836) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270279) (lf 109962840309806) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 9372081013107238862932) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3359103) (lf 972891879727824932) (lf 95117487743115)) (node (lf 167130062766124) (lf 6715326497336932417564) (lf 167130062766124) (lf 167130062766124)) (node (lf 14027432081) (lf 7084369473998944649260) (lf 14027432081) (lf 14027432081)) (node (lf 130857723298000) (lf 698139315632504846) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 29139004465157) (lf 11678277678) (lf 1108015265201700972) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 7822284264148849655836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 1008901980485697582) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072701) (lf 1130537657895387172) (lf 2072701) (lf 2072701))) (node (node (lf 1286299) (lf 1135012667535654947) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 7822230222052832739358) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 8265105215404137693238) (lf 17248821471) (lf 17248821471)) (node (lf 3326229) (lf 1130537660848177232) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1098997065730392076) (lf 1543626759)) (node (lf 15772016811) (lf 963865987433283630) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769480) (lf 109963377180726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792429645) (lf 1130494775062216712) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7527046286980976582794) (lf 95667175841838) (lf 1071975469710950438) (lf 7527046286980976582794)) (node (lf 64324987412501) (lf 112160655638556) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 918828887218683948) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1071941932995690510) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 1144000075715428380) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 9297978767246163886132) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 1130534359494672422) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399830) (lf 1144030862041055299) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 864777995108745246) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 9371864829330008408128) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1062977065811017832) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 1153052356020912142) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 954863186225037366) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980237) (lf 139651399532616) (lf 13758980237) (lf 13758980237)) (node (lf 139104127590573) (lf 1107970729612066824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938927759) (lf 139647641436227) (lf 1153052358839484472) (lf 96217938927759)) (node (lf 134702591025301) (lf 9297933718055750565916) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 7527082325669036064814) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800691) (lf 1130537656821645332) (lf 8523800691) (lf 8523800691))) (node (node (lf 14429708439) (lf 918829986595848227) (lf 14429708439) (lf 14429708439)) (node (lf 2056383) (lf 117658348077086) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 9371864822732938641460) (lf 16980386013) (lf 16980386013)) (node (lf 1157564759124213952) (lf 1107986673805738040) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12953297041) (lf 85771571281948) (lf 12953297041) (lf 12953297041)) (node (lf 15369609349) (lf 8265060166213724373022) (lf 15369609349) (lf 15369609349)) (node (lf 13134604257418583777316) (lf 918844280381472840) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3211569) (lf 1108015258960576620) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 8707601867903835865096) (lf 1335429)) (node (lf 99517413499013) (lf 12214992950) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457260597382) (lf 105564659515436) (lf 126457260597382) (lf 126457260597382)) (node (lf 6912794663) (lf 9298122895628379537484) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3252619) (lf 1062968269382451222) (lf 13624254603)) (node (lf 131403384971407) (lf 116557896908878) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644899552838074382) (lf 783720898397323308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960233) (lf 138003205947404) (lf 16040960233) (lf 16040960233))) (node (node (lf 3422724115) (lf 810734798842003486) (lf 1108004269548552272) (lf 3422724115)) (node (lf 135802102669491) (lf 7084369465202851627036) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 9298023799943902789678) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 936838892849070116) (lf 7986913385) (lf 7986913385))) (node (node (lf 1515669) (lf 963870381587324982) (lf 1515669) (lf 1515669)) (node (lf 12953559213) (lf 7527055295275178770462) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 9371810780636921724982) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 140754334302278) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122437) (lf 3457359) (lf 1153051256106614792) (lf 1122437)) (node (lf 1035927981531652258) (lf 94567664304172) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035271) (lf 123156980039726) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 85221278965768) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95117487743109) (lf 3473791) (lf 9002947946860493013028) (lf 95117487743109)) (node (lf 3691421747) (lf 711654508266242076) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 9371765739143089799212) (lf 15101206673) (lf 15101206673)) (node (lf 7986896979) (lf 1130493675953225742) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147925139) (lf 12214255651) (lf 140753998905462) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 9371810766343270563868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 9371900848231422787630) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719085) (lf 1130504672680280102) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1144019869408149568) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 9371756724247253647390) (lf 8523341879) (lf 8523341879)) (node (lf 15101272273) (lf 7527172407557188288576) (lf 15101272273) (lf 15101272273)) (node (lf 3293463) (lf 140751448006736) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 7674584203072756809742) (lf 4764917767)) (node (lf 3020251173) (lf 819754097892048948) (lf 3020251173) (lf 3020251173)) (node (lf 15772262603) (lf 123157516910646) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 936833943771676680) (lf 15906726093) (lf 15906726093))) (node (node (lf 25840603750411) (lf 100065222352950) (lf 972886383511781432) (lf 25840603750411)) (node (lf 64324987297813) (lf 138548935098396) (lf 64324987297813) (lf 64324987297813)) (node (lf 186924762046546) (lf 963864884029276204) (lf 186924762046546) (lf 186924762046546)) (node (lf 139104664576181) (lf 1130538755930636302) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371463) (lf 783720897659125804) (lf 47830836371463) (lf 47830836371463)) (node (lf 516123) (lf 9371909845535072895004) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 7822284277342989189172) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106302) (lf 140754334040102) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819095695) (lf 1135030259721961539) (lf 12819095695) (lf 12819095695)) (node (lf 17248559289) (lf 9298023791147809767454) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 1135012667535769664) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 1099005862830047336) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188989884648439812) (lf 3195235) (lf 972878684514353172) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 900825488254632000) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 14362001486) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 140754333794312) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 783712101566103580) (lf 8707800060372300988486) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 8264952088618760306734) (lf 16443416725) (lf 16443416725)) (node (lf 69826975260759) (lf 747682760361295894) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488019) (lf 1008901980485607470) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 6420241643651337650206) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 1135006070466002996) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 936857584546742342) (lf 3219847) (lf 3219847))) (node (node (lf 1843393) (lf 10604380190) (lf 1843393) (lf 1843393)) (node (lf 125358017413252) (lf 963857187447881758) (lf 125358017413252) (lf 125358017413252)) (node (lf 15638241445) (lf 954873077803106376) (lf 15638241445) (lf 15638241445)) (node (lf 3195187) (lf 1130537662861443182) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p40946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a968c62723e54b3e0cb908ea59b185c96352c3915a1a1e43885ae848b189c10682450512430c96183e30826140c38b874d0eb242f43208686a59700b4018907b09ea17f4964c44b08014afe102830f04664afc3f152c7a17a1a9486152c5852208c2961c6170d4a42f2960c289020d4afe452879901054af641792b304614aee02481aea57306a485b52b7835642ba95ac0190c0e13cc20052b390da1faa958c5e30d394abe90e8884a55b0a4c11852aba1821c5c3ac90c28a6310ec913452f8a5e157c29852a980ea46fa953c539254b133c29652a38d82181c2f3482d905a05a2950c60709e648a2948c31725214126019802f209120b6945882ca53f186c2848412a53b222c040833d90da1e8219dc33b06e20cf294dc5fb0c7d4a6637582c70ddd4a4610292908f5f227c3d752978a32108294ac20504624a4e9218080a523185402e8232a51f081408e830f04664a360b487e92517225c3de430980de107a182c30906d20c12944c1b50e5a163c1e2875322b2075a8d7c075235d4a1e0bb85a70a594a160a3857f0a014a0e28b841aa5034a046b2839919514a061c78389071632ca379c55b0aaa0f443b046ef8de6176c377527f8daa1b5c6f344ed89da15c293ec09b01a149ee36086eca4f31b0430386eca4eb0f3419a45e58bca00aa88ed11d222d413693a904ca4ef206c4465275a0ae1c94829421b840600dc136821aa23b447439290e4a4cb1b04932527381360352938c7310e5e1dda38dc6c10de11c5e38b85df0e3549be3188244a4db0f2441d526b8202094404d8284a4d315cc2ba8402a4cf230c40cc365104a2062408c8a31021499631487590e29498e13f828704a2034a930c7150e260ccc295525f864e14aa92ec09b01a5496e0de81b701a5496626886caa4af026c07f5255841e0944015525380aa48ca928c3110465493e01285e6a277187c208c3e3082143be89d872521dd49361f180610825492e1618384a4931c84874524786da0dfc13e5245841a18b42f35243820a1e62455c429115549061b68570a47f0a44529523da47a29ac3698a68a47b1b5436b8aa6a47701fc3edc7db114e1e6a91cc8890ff3227c3fc52378c7208c491ac105110948c645287f4915722ac918807e90874874421523387c6104403f8827904e48c64528798a3d7008c8f5522f885a109c72e522d849e0a9277bcf7505b23bda915c4df115e214e4518852a4531134913c03f080148962f387330d8e15c2455c3e3040a1f8c41382330dfa104a3c6c8ab0f1a488e43885b0a4430e341ee48a1915e1ca43c7c78f1141487e3ec921d914a209a90dc31118ad4866101821a8d871ccc3618570a42f1b9c3a3521582ee169c0f140db8b520f5c3b140d781ae006c06d52138e6216943878760a42306d41e080e703b1483e37186dd0bcd483639686f90e9d482e1cc86590e75482643b88791041481e1e58762a40b143c8d2d1a50fa11d262c08748a4071cbc3a387490d8218042f35201841600f430482f5045147fe02483fc8eff005c3bf877ca3f301cc8fc51fd8b661d548fdd15710dd47e6293862f084547de1ea8764a3eb17f41fd51f3841a0c8c12151f18bde086a3dac3d10ebd1e1e3c387b4a3df145c21044f989d613e42b851ed8b5608028f5c02701fd47a61658384a3cf15ec24351e585860cda8f1d0e5222e1c8c88f47658e621d928f0c20b009600aa8efc4cf0ae10bee17582fb0709477621c91a6a3b7180c2408402912b229444a51d9873a08028ebced91dae15c28ead1d1110d474e305804b07fd474645387daa39f1b0438c51cd8a3210f420e51cb887e469e312841e8f6f146421e8420824f049c1c2478b8f161eda052c1bd01491f368d387cca39318ac8e3c633054d46e68dc87cca38b19fc15551c38936458e3c887d2907f458c41f51c18e62091431686310ec946fe319841ea37b18c412151bb841a09128dcc8b910dd052e0a0814b005520ee12782aa8f2f163424d8797107546de8d485b2a36b18cc21147a7913e1e9a8d9c8b910751ece44b87b29123227c448480d8d821baa3cac795101946c63978748a35f18cc12151ad90de216645c8858a3571f0c43847918f2220fa3f9c8ad0fe51e5e3cb886f0b6546a68af8870a34f22e4454485f90f2217a8d2c78f10b9467e8cf8be103e62b228cfc1eb233d468e1cf9182a343202445187c4a33f079459f475f8e621d7a8cec1b9037a03fa8cdc3b90786344a39cc6d5072a1ce28ccc809114622ba45bc8b7117220128cbc24f054d46562eb8714a3271e4c4595191814e194c8c1518f8c521c528c6c3c51785462e8ab88a8a313457c8bbc39322ed461e19f8379055d461610782110709460e1278282a30311842b8517f8e5e0eac33d874aa2fb1cac39c517b80c6024c00d80fea2f301ac07f51778e561b5439c5175a2ca0f728b9c81f0f8722b43e14807915a201a8b8c4c509c545be066821f050945b609886cd0a0145ae039841ea2d30b0c8b3c24f07460e120e2c1b3038945968af881e90fb181c2004105914a1f8a081c10300420412411c79510451dee3bd887d0ba9458e44e88bea2c3133c280515f915a22aa8aec81d22b722e43e6515991821f5643c87d4a2af22e445b5155814e0a0a8a9c3a304fd1f2645b88b910391e4e3c987c8a2a306cc1c681c4a29f06d42c883b703ad) (q (ReplayFast.packedGroup 6 0x5a3c0c781002d1de63bc80168f0b1e1400b47898f12005a957c61f00c2123420852ad8c56106a955c05b25fd1df6030877ca4b31ccc92c421b8be6086a89dc061227548560dc92148e931cbc3a452118b364842903c731240d473603991cc8f6f01cc3db412f837604ba365c7330d95096e107825a8ebb1cc43ae47618e621d823b1c7310ec509061068240847f083411f41cd836e0732115c20b045508a61058228844f082c113423d841a08f2328c7350ca11d1e39787468e8b1cbc3a247438e5e1d0a166c21105990896105822483c706e40f1474b8e5e1d2a941c39b22f9423e038908ea4ef18bc98a526f80e24b42909c3d12425036e39880daa2ff16048bf523788fa0ffa91ac37906e60cda8deca1f0df628c28b4c4cf0a510a1e0b6802a85030a041b58286a18710ec20f50c18c56107a85fc60325c142f61e69168a177077407e47ed90361fb285cc7590e2d42de2308486a1630c741c2475b8c521d6a857c205052648da853d2350c71417e82f90b6a11f083419991bca0f74abc31c48298efe20a282fc1a90009407631792829e3f137c4388851915a2142446c1cf040104a6094857089db13ec2764233840a08ca433c2050c2a4bba42ec3a707091e8610292ff05324af23adc7590e251cfe038820d066649ba274c6010e7d066e10292ac800b42dc0d58005033642dc857875b09d210940cd90b7215e00143d084210c5e3c7a3d0c005256a1c9485f44e9a03a066c446907b09d24bac85744e9a16e00143ad90b7259e001478f803100a2020431784e9214e01d421144f18a16154c42e88a310cd13a600286150f4221b43f584f109d13c8630a92c4911b068485b475b8a2e3c7a278c06f084513a6962905e8337066c85b42f789c24b0c428419b833642c2122c6c10c0e0bda0cdd01d00aa0014215861307c6091420985030eb61e8c3d0881b10da22343f5819b214e1df418592b7040a08c414990bd01064aaa0cdc0050c260f8c209850309d242bc0cd908f0a1243043188325239e18e42f690be89d3001430983e30826140c274854509e23c7e39190c08eb70154002842b010200c496d44f1800a18e439285e90bd642fc85d90c289d3083400286371e423c7c3928723217e430486186c10c621c4c3ad87590d6e1db430085490bce13a427886490ae1209e3d192770c711ef693b87a2848b00142158826800b42e495c8625048a109400293112039001685c92b90c4a091421280050f794b2e921807a800b0014984831721824c3485b45238a464b7a94bc7a1056a21b43fd516b80e64a5a3f1c625261d001600290b68f7b45ac8474005a612081402980052182187411987e3114a1e6485c92cb00f50016122842521724ae4312930900a6081498a908f261601bc82f8291045e1f8c3f488a5112e1e643de8004a62b01cc2938420800b0914984805321724ae4312842500f600140b4850308354c3685c92b90c4a4c341225309a1724ae43128245084a4c24853528f80ba4a3a989c57b0a014c46034841ea61f109420f530d884a4a0a985d2b9048a10948d390b8a61301d420f51fd8b1e47f295cd2eb25711eae45287aaa60f48c415a5305820e0a2415a5303804e041a946c3170a124a343be52b9a16e4ae4858489b8bfa226a963c00f02c54ae695c9303214e42bc0308245084a42e42fe863f0c46430496392cea60706a480e489b89ea226a409c8b910260d92963c3130a1242e496585fd258e226c83d811d02d201ec3cfc7bd112e1e7a963c4f30e4242fa95cd0b90c4e09142129250848b42e412292b900de417c034901d00ea429c02680010f4221b43f592c50c324b1a980c20505220004921822ea57342e495c8244a58b081496252fd8d821c4a95cd2eb25724bf297fc617092e104297ed2fd032e42da97ed2fd089642da97ed01d215e42c4026908f25fa429c3139250a5fb187c95f51af841a46ba122c2452572407297dc0eb0f5e20aa97cc5670ac214a285dc73f21754bde1bc82a4a46348c43f152f58bb61c4a979c62725e3113c92847b9914a1ee2977c30f04654b8602292e08107081404152ed8c82196a975c1ab216d4ba60e580d2a5cf04740b452978c4a110494b52e583ba03fa959c3e3062e4a7c3be92b3105d4b8e2fc804508724b8624283fe8907120c23b8570a5bf14742b851ef8c4611048f74827904e000296ec32b06620e1243fc8a710fe1752121c20d04854b66312843924a317f431f4899905e1a24436889885ef13fc17b86f0810b07f464940838c3a4942000c08300020212122d0b925b2091296dc1a120f51cfe360873f0dd54b6635590c2848b42e412292cd216d4b5e3e187cea5ab095c1c252d3840a187418b8232a59b1894964c441083d091685d90b921620f8c02a90b7259601fc3d187a1103621b441887eb048a0c2c3be90a7259242bc192832321824a7c84752c9a1724b3402a90b9259601fc3d1881b10620f8c0cb908f253e1e8443687eb048a0c2c3be90a70ff6104c28190c12172189c106824105124b4c96490c2a5a70d0415c834903420c142258c48a59317ec360929b0e2615143b386ea91370124964477d840a187c119424580aa4b2c03f87a110da1fac3d1881b113620c43cd88a70efa0f8c0cb908f253e430412290a7040a187c1198413046205741448291002e417c04a810103d2) (ReplayFast.packedGroup 6 0x1548a3800f2282183c3f9803121164ba4233847d224a122c42147f3a0f644943f99136a0f74d4481e8055228e003c8a0860f24651fce22285bf08fa1302346c60f091641ea1edc5fd088e172a007c00f228e4d4481e8ff91fea0f6c88880550d1a109499e905d246e1e6c3cc91d1020a03b486d862700da1fcc86593570bea4a6c8a45237a6a240f482e91dd805e01ea346d14707b6444430b9351207a01542fe868d21b60a4c45c8231224a1fac223833d0b9601fc017905c8d1b451c1ed91110c2e4d4481e800f1ff23fd403687f321961a34019937722491fce025933a8d1b17f422385cb20ba432c14082671841173602492bc8b97011491b443f82224b921edc00f00de47720cdc5fd26c503b630c819a8133072c085927c801f451c9a8903d20ea013c14a800f21ea0f6c21f8105243a1eac04c90db0c4e172c0758095012e4174076911100ea46bc12083210556093c2e681cb008203640688467022a44949b5807f09561a2e422879c8b9b41d400790f526a240f48a3843f020a026486d921d0f56013c14a85cb01d6025c82e80ed222246bc185862700ea49bc85287b9211604740b485030845172e2478497224a444403a91ca887f003c87a83db26a240f4027879900f50f6e9a8903d005a00cc01890cb21160b462ff826f85e608a2007d351207a003c018908b113644da007d36f20ba4d4481e9147009e4e043cc921d01da003c88840eda67a4aaa04cc61910d9004616d9378801f451c7fb8ff3052a4d4481e936f009e4e043cd8799112a1e743fc843f0f5603b40758011001e02648e882b5057217341c583db0b3a1d4c45d88c10fe61ffc3ea826f05a2075c10e830d0b961ff22e6c68b0b9a1a3221fd147091e4dfc21f9124a6df4d4481e9147052a013c017809727021e643d580eb091e125c9bf936f22494e069a8807b20794dfe9a8903d009e451c24b9111234e01d403d90db0f321864082886ca6fb0cf403d537b80e6469a9bcc5f504394dde2459252a6eb0534181537388be19429b8c2c306714dbe21f91108fbf1f7c09e533d808a4cf285dc06b21754db6225863ea6d74d4481e842925b244429b4c62526cf110431f5365888244da9b1c43907fd4d863198240a6bf185c9aec055005e48ce2459232a67b4d4481e842508524cf29adc1ab226d4cfe177933ea6b3109c31c507ba0f610429abc03704ce48629aac05d061e08ca9a9c60904514d460d49136a69f0b0c1e68338a69b1554296534b8bae107a9a4c5d7044d4d1e1d19182a68b05348b0534382e204ba9a0c5ff044d221e8e888870c714b1e02b87ab0f724b1c074533f84ea089299ed1250bfa48da99dc6270bfe4ce61218241045242f411353378c1608a299ac37305054cce3058226a66300f411247df8f661f7a45cc61f00c20a4c24588b8a65f19cc35b52df8c26109c208882b243a211444292dea65b0a8c31691ba915b0a8c456532b879e0ce2994c86f0b614c9e2d8881710e14bee02d92ab052a4bea992c2c305fd4c8e3188240a6430b2c92c40ef84ae179a076c0ef001203b2421c84308211a2614a8688a63f0a54529409d813a096a98ec3d107094c6e2bb8742a633180c20153178c56108a433c05d10cd4c5642487c0a61f1b043ad530d8c8e4a8a421c84309554c2e0a1812ea61313d420052df895618e423392dea5ff0d9c19f47af8f5e03aa977c03f25d717f41ff52e18c4618fa96fc5e907fd4b6e0338092a5a3188c97e52cf94ce0d2454147af8f5e1e02414c82908214b0e04b877ea57b13fc43e48a580d2229295cca27094e28b295bc62325e14ace38c8713079e4a7e2d481e291030474440528d839a0802930c4610149492678d8f1d0ae1461e1e691869e43016479052178c2a08c2906c62b0841482e13082d30ffd47c630f8291117322e489d51c18c060ffa857c05b255e187c14888b990621fb411848ad8c5a0902455c7b3002d229e3198420914b189421048a38c3a22aa44fc63124c122760299294912f185485748838bd618e23d0c6170f412206030928c90f308348e04877809e3c82436c053258921ae03092b290d30f8c94f48658e3e4922431c20323e12156395920a909b1cbc90b48258b2a48320e9c1b503a507660da81d88e7b1cac39e42198406086210bc203042d0876101821c838f06cc0e341c9836607220e1c1b30385076e0da81da83af06d40eb41d5836a0752117c205045d104e1f184128463081411847518e5a1d423abc72d0ead1d4e39687528e9f1cb43a747398e561ce2207c3e3081d1cee395873a8eab1cb43aa47d7904a1f5a3e5c8250f95211e43c8846909721e443b481b90f221523c4c81b0f111e8e40d87a28f0b21b43c2482f90da20ba3dfc86d0f7d1ea643687a89073227441c4835913a20d22fbc8a30bed20264518808902f22b440b47ff915a1ffa41bc8ad106d212645c8848901f22e44074801912e20023f7c8970fdd1e0e44f8782908b227c4224815914e20523fec8a70ff91e9645387a49007229440147f1914a1fc23bcc8a50ef117de44185f68bab22042ea455390d6154a424c8630aa5211e4348552902f21942a944cd909a133240ac8490999200e42384cc9003212c2664365902e0d923ffc81506c90b0640182c08ffb1ffc16047f18ffa0b023f7c801058109363f8824c8f071fbc12640178f06))) (q (ReplayFast.packedGroup 6 0x3c13888ad21b6187c07992df113a0a240f08027229507860078271115a436c30f9351207a014c0c8908b006202043cc921d0826140c082877d06164b7c07981dd031906962ff936c832306948a0804705a24b7c0c89136834b078487a908b034a44da87ac1e1001e09c445690db0c3e4d4481e80530062020419e888b05f60bd48a48ff98bda18e217dc60b009608a20f0c00f04e222b486d861f01e64d4481e80531ff23fd487a92df224a422c0188081113a1e641448105243a182c3be84130616140c3929149258e009c17d81e103194b1e138914b83ba041a17dc01b01420bec1145125a466452a079c27100d601bc8889351207a4b1c8a0842b25be003c45690db01e644949748019266d4ba69a8903d0856187c02982f305ea422c8a48031214b17b4040833d11164d62079d351207a09c40379111258e4504215800f115a436c30f806b214a014c97487eb0efa00043cc921d082644dc0b08445144603cc5b752e9a6a240f419e8081005e44dc82e92e58c1611142e552df801e09c445690db0c3e42949a8903d00a64afc87a52c7801e09c445690db00de444430f806b214a4d4481e80530c4217fc9ad90f50c7e109495f48ad80da22b2138d137034209c295ec799020a21da83ac043044d0c7616c821684e3422c18e827122811e8e30587a284e309c486d9351207a00c483a804f25963c8294ec6a722490c7618e800ea4df17d416f807b0fb6087291bc60b00964ce28f9c07123e548ce023860905fa08a28e6c04507f946d621b9308a2971c948a44ff78bde4d5a7f9c60b0096100a138d075001e09c43dbd141063b1a948a54271a6a240f4007862d009e09c47f9824105120c7486580330bde2254888841f084a01fc3cd879d23a21fe410e834905710c76025800f0c5a0904150828904860d043db836906724d4481e831d2222108c28c91369fe74d4481e804f001e01d4888842b0c2600043cc921d0822123489286a922951ede0078ff91fea0a24150829d070a4d4481e800f0c5a0c748888075235e107c1618425044a46d4000431d8856184c000879d067a1fe444582b50c7209742f4822684e34d4481e800f0c5a013c7fc8ff521ea09c411f91af04860a8414e91110046006444a90cb0f6e0e1417282cd0bb608a2138d0f526a240f4007862d009e3fe47fa830b06460c8418e90a504e20a2414e8235070a3fcc7fb804b21953fde0169351207a17bc44a91110846107c281842500fe1e6c3cc91d10f724d5c82e804125ce422a7f9c38721ea4d4481e804f1fe63fdc3db91110846107c2818425239a432c01985ef00fe1e6c3cc879d23a21ee43fc92190572097c963816903a2048c3ff881f07b947369a8903d267e0bbc82e82250fe646d612e9296a28f1fe415a47b7a6a240f4027889521964cfc177905d044a09743db48958c2610ac44a4271863a0c84007862d26a240f402782410042006403a91110856184c13890cb112b00cc327c5ef20f509c67fc8ff50c9e09743db905d267e09c23dbc61326a240f4215802f012e1fcc929879b067a12343d2888b224a02d431c8467226e17a422283fe8c9f089411382ef0bb2096c1c244ef8c9e096a08dc5e30bb21bc2007d147001e450408d905d09de1edc86588878bde183c44393568fe700bc027807e8f6f44dc3f9833d111613bc08d905d228e003c8a0860f26a240f431c87b70bd217b4892804b22924d742799111086e10023f9c4ef26a2000481e47df8a3210dc45347b789de451c00791410c1e18e42f485ed2292111427987a380961002344c0810f3647449ab44ef801e45043d190a50d12432c2f784ee8d134d4481e87a3214a014408d905d084a003c8a0842d224a10ac8889137005e3fe47fa91d308e611e428a807b083a1e6408286888f47003c8a09351207a10b4892842b2222473489b44ef823641749a8903d005e014403d9351207a003c8a09137085644442169125084a046c82e802f1ff23fd43cd879923a2041410e86890f4613bc28a8473083e175c2ee83ff00361192277c47909de0fec8ff860721160b7c8a44689801e45048a3807500de1a223d1d351207a003c8a0842b2222109420e4689a1b64a7483a45158a2a144c2b8411b801e45049a8903d02361094216842b224a444489b804508fa48dc8e983fd0bd2175c30390cb09b613d43db91490066422c85282df023a17263ef821c8237451c00791410c1e4d4481e811b219617bc919411ba4de4d4481e811b20ea013c040811b20ea1e8c8889147001e45043078799067a225444586390b9217a43449237091e449208dc043041649bc3d19111001e45049a8903d013601bc015811b0216495c0e791b501021e6408287b90fe6140c0c08165214946d69a8903d00a2014c85290db030246d23f9c06f0202108c14486330fe54a7614c9216a4df1e8c888800f26a240f401990cb0c1648dc35b427184e20e1291bc4350b9548ce31c8843911620ae19e80008f47451c00791410c1e4d4481e840500aa1e8c919841124a620ac016803300622114865908b1086182c892868d09564b7c2f6846708ae452427b8402a467125c2459075021a44923d1c0450f4541ee94e86388fe7485c86d47a3a6a240f402a91470fe641d495588310f46020400786b710874d4481e80332196182c2e58445226d1fce04d9351207a) (q (ReplayFast.packedGroup 6 0x513e02a807aa89b02d4004807aa8973e0c2148fa0a88f3b240f08f7ea86f32740dd81bd23c21a9479d507b837a06e41518106993b3274144942520f650dca22c03f1c8551068e887f6a86f09ac15a87f723a2086c8dfc04b007e394283dc37f06ea327415382ab05125094016943b283e41ec2f992192377451c3ee507b805a15bc2b2855d0ad6507c83d82b50ff60cf4000807b084a0154a224c9da84a0db41bf82832876507c64e9441237e39448dd86191e2946eea1d9441237e39441b6837f0506509464e941f005a06f40dc907b2376511c3ce87f9287e50daa24c59127f9511e000802d0ade15942ae856b084a01ec02a805124923bf40be88a6a88b0c24924507b8c1a18cc3138f1b1e5201542f5842b20f550de0838ebca37f17cca1b944106da0dfc141942528763274320941f037a06e410d87dd11221fe432d943f08d646fc72f94451c8d46fea1b836d06fe0a0ca12943b193a1904a0f85f304361f74448865b08d61fe4a1f87e1056a0aec1499447067a06f40dc91bf020e3b228dfc1bd0372041c1ec9425005a06dc0dc91bf0402170c77051bf897a01ec02a91bf1d89511e0de81b91d823d14a22c11101f950de1b6837f05065094a1d8c9d283e50daa21c05125cd50de1b6837f050606f40dc94371831510601f9424a87f0a5415a4c9da83e3cc464e803f1cdd3276754802d1432086c3ee87e10f4e0cf464e8111207a3b5a64ecea90ade15742438faf08d615bc2b2855d0ad606f40dc8c9d171202d406f943d820e475aa1dc1bb037a4782a1cc26b184548c61498c188c330a4c30c8053056a48c41185437852a041c740541fa86e507c752543784ce09ac7965435a86a0a541488f54a86b15bc2b2855d0ad63b04a19c29323ad50c60de81b9020d50ae0dd81bd28615096a1281bb037a50ac134826b28623a2294ac1bd0372041c1449294a863082c015542f876e0f72a16c10f233950ae1b6837f050650a60de81bb126a00aaa13c111233950961b6837f050606ec0de8ea50056082c79682671269508e3538e98a843184c83d541f84d23a22426c57d074e2132a0ec0b1038d506e32f866b0bcd452625280b1038e45249e55419a2ea1ceaa0bc735282b19342b84187841e083415241818302061c01554138b1e1cb40d98816a8230954155540f8cd219742f3540d8dbe1b942f3540b8b1e502694e91fb0b61501e2ef85d70de14a761df929ca80b46ac2d85403a35616caa00c5cd0399032e30385cd0802032c0e653ff8ace158429653fd83b24fee8dc85b0a7f3163c2c88be0a7ef192423253cf875a1d1a156c585279d0aa6156837305514fd68db8854a7e7131442453f18eda4fbe34b93eaa7bb1c3c9ee4d4d86920d1c6a65235a46a0a9a9c4c34927114fb64118552a7d70f543b153e9a2be4ba29f3c631047d4f9626b812ea7c70e848d853e18aae14b29eac59d078a1c0c9ea53df80da08f29e4d3c9115d4f760be8338a7b70f142ce8754a7b31814113538782624e1a933c72d0df60afc9338752a7af228494153d582c21d5c8ac81daa38b03748e253d380e208f29e8d157258d4a762c7929ca79f0eb48d853cd8db646629e5c45b08e14f2642984e2a78f08d493a53c58e0e1c349e1c66d0cc2179a9e0c3b9272b16549ca53bf87721d4a9dec8b525d14eee1ca86db22f94e661d59398a76f02fc9db53b9849e0f5415553b7816e00aa9dac2c306054ece2b0848690af180c20047958f2a215a9d8c59d258d4ebe2b38486a75b116c23653ab829a14029d4c22d063146661ca919922f91f4640887d0a73315dc9cc53a78c0e0ffa9d2c62d047d4e8e34b83d5054e01b415553a1a2ae1d529cfc21326594e76269812ea7371f2c42b53998ee24e0a9cbd15f22f94e5637c8752a727166c07381daa72309f43028228a71f0e6c9c6c6530e754e2e267852aa7131b5c39453878d9a0c0a9c2c06d00554e0e33891b0a703212c2d6537f8ce64de60638282a6ef458c24e536f878a1d4c9b5d15903b14d96317841aa6bb46c43298470a6b7029c3298282a6a31a143aa533f8b36058420391c303b546668cc82e2a67b22ec8af8738907f1d5441f849ca673152c26f5337860e0de413f532d814e0a02984c6d322f94c0e2cc92c6a5d31b4c9414511880e144296fc7030ea54b1e1df929d8df61d4a8a5c3910162072609d81c8a29320e43e3485f90be23028a0c62f262144de2328570a24b196442a80b1116220e423851118092470287ac4f70ddd436e0ab86f50671432e039841ca1630f3485882aea0bb17fc452c03d044d110e22188a4a07b013c03d485d8c3e08c23dbc6f10dd60b0c42e42d180da4cb2138c06b260606320c8c03324763fda079c82b0fc1003e0c89351207a003c13888ad21b6014c07990cb006601fc3cd91d105a2078487a905d1fee1eda87ad0f504e20b44037809b0216040287ac19126a240f40078271115a436c02980f3219600cc03f8799020a0b440f08289242e1ede9b2914085a3444400782d10f6d422e2d0876085a309c407990cb001e22b486d9351207a014c44a419184e2003c9a8903d084a0784888842b032245020f0c06f218106460079351207a10a494e40f3801e4d4481e80f3032210948609111085610a494e9140832303cc0c89111001e18ac21190c10a7e44da0c8d35b26a240f40c8908b0062) (ReplayFast.packedGroup 6 0x1a9e21e87e30d4d25de21e869f0011252602992cb01d91a9e21e80090d3e00bc353805300fe1e6408280ed259a3f22353c62525923d2221ec405043602cc1bf81bb06da06f47508e671f4e3d340178053087a3f6c8f0827d1e52099c50c81190d4e1a242e39294887b014c0dd81bd052603b43f387f9056a099c8f08f28843725240598eb71d42086c7ed837f03760db41ba81bd087a41ec1558ed1052a478413e8f2904ce306221ec43d1f8125260598eb704360dfc1ba8f8712ee02cc75b8e671dea08347508009037606f430191e108f600ac0248ffd1f8211144a44ffd9dde3ca402a802f24de3f7a77ac21b01663adc7ed8ea106fe06ec1b681bd1e9a478413e8f2904ce48c275bc6ad001125e67468f551e82511c7604977a84e0aaa468cf311e361e9e30b925284371a8c00440f3806600bc74440b3801202cc35180090166191c079842506fe06ec1b6837b0ad606f430191e104fa25dc7218e511cbe099c01b8ff7084e1f7472d8e630f4e18ac0f0920d1c8e046428b821b11a2119c2f383fb0cfa1b743654977837a06ec07991e101661094216842b1d32412482f8f7f1fee07843f08ec9067a40f2059c1bb037a478405980f312ee390c7378e511cbe099c7fb84270fba396c3fc82b505120a4c9b08e5492ef10b42158fa11d3241247d7905f1efe099c7fb87dd0fc21fe419e82b505263d143ef895f904e3c1a059c0f3084a00241bf836d287609f4a12842b01663a747448e950066180c23d911107f641ec74184f31d023ab4027926e81670db41bd8f9301663cc47e482670c0611ec88883fb1dea13cc7fe895b860e0b7c60d40b3a0f602cc791895b1d9902ce83d836d06f6180c8df847b00920fec279830701663b9475b895b84ce3fdca20943e81670dfc1ba907b055600bc0db80b304ce3af404b804f052a2b340588cf7129602c4099897712f21dfa059c02f289e1e948e88ff71d7a025c02782950166256c4af8c9702661dfaa27c02f0f361fdc413943f056a3ae43ef94349f2700bc2b785650aba15ac9248f8f1f06099c7fb860308f60fec3ee87e109e61fe419e8f93056a209c38f828905263c0c7cb873f1e815096a278008a38f02c4519507b86fe0dd40de81b9020e471c184494b8f3601ea4a4c4f307f518460f0811881e750940de81b928a2184401780f3287625243098055112a494c82f848b091a3cc475e9295020e0a8c78a49498ade15942ae856b249206444438053009e3e3c7a088ad1d8903cea128611037606f407994530322221c029804f1f923d2483d8ecc81e75094308837f06da03cca1d827d086e00bc0db81a1032e00047728efd0f32014408e894b1292308456a80a90ef140062f1867c8c233a74a2b943b1d1217bc000833d111618e43078611086e3aa480085172419515e0dd81bd23c25152a28d42528a2002435786a30ade15942ae856b28765154a2b9249110e3e3aa2bc8951e7551567448e95112b015444a545180121a8c0dd81bd28a23a747e4888728a74784791545180121a8c21e81b906fe0dd40de841f0c660a9c0839435186d513e3578e7a912f018444b5447812e511624b92faa84b390c00481bb037a5092a1cc3ed005550968f08e51110e39bc3508e7aa0033ac479c8191110e014c02790011eb641ec76e5423a84618b43148f5aa84740043188f54a6cf191c92253578c0645aa8eac21f04f917960dd81bd0bc946fe301844522d711ec1ff405b86223112004c00900b6509264ec5ff0c4a4d9c7e24217a2d63f1202dcea5005a012c01f941f1e5a39ac02d82171f8a209c7868c9d1fae000403d842b00a63e2c3ef8f50993b00b44138f0d22d6513c7c5482780a201ea10bcea50f36474490c82171fee17a42fa82cf1fae3fbc7e2856f06da157427983fb0dde121c358874880b700fc735804b1e5a50dc3cd91d11fee3f5c2258fc48013509401f805b0012398a10dc0970169016e1b6837f0506509464e8009288a09ac2b7855d0352016c2438e5f08d628f408c91bf043633440f08e5b084e399c21fc6a51cf5086e2f9844b086e399c72d861326b2475410d405ba84a327400481a9288a00b48df82030092086c22290c11cb60f8c02d94271c8e025c413405b837a016c02f8e47087e3932413ce4b0fb21de408e81971c99002664e9425005a00249ab8e950c56508c75085eb2876209c3f0841f067a50de2128000a847327400486a51d694d5e0048c9d284a00b4a108ea126ae10a4a115357805a015403f879b23a250ec74485f3104f507c90c8e8880133274a12802d00124d5ca1b8055104e5084768943105120a8c7a6861f04621f948e8821b00963ca2a10c0550bd610aca10482780aa00b4413804b1e52086c9bed37d0fc1209e2f5842b0c26209c3f95437805a50dc13594390f361fdc15a8289286240f476254398ade06ec2b2855d0ad606f48e8821b23c24922a1bc62b086a107a9abc00904d65094016935708d63e9c025905f1fee1f743f087f9067a0ad41449431207a3b229abc56f0aba121c1b6837f050650e2353c425085a07847c340f381e63fda004cc9d284a00b4a1b85f326ae1f8419e86a7289e17cc9ab87e1067a1f743d3826b005a5144212807b0012013c05a846b288d51462f993570fc20cf43ee87a704d61a243f98009016a11ac7648f7f08720782353c6a71939)))) (q (q (ReplayFast.packedGroup 6 0x3c42632c37f06ea0a9c0db81b9186e2dbc56a8c6518e20ed41c68fe7a4223be68ae83dc9c87390c0598019036e06e477c8201097212d48e04ef99c8602cc00c84b7097a470275bce4d1cf7123c2468f8e9ce701d49b04e6f93ee28fc0588a969c9b15bc2b2855d0ad63b248eb848b1d89390e46680b3034e38fe08c8c2292fb06dc0dc8200919b23340d586a10d4606dc2b2855d0372171410080b3010e0462466c0b30d3e1a8c031806f038206ac22b944b18ca288c34f86a30ca60d0405981b70372021c0d581c1023201bc07a845728962b545b78c37071a0edca0c8c750ce20ac4610407b92fa1a84059804d06da06dc1ba81b904020f641f08351033e069c50e81c11d6a06dc4f388cd119200bc03d879b0f3a1fe471f8a250ce62864054877f02663be271fc0b10575308e0dc89ff0ade0dfc2b283750aba15ac1558a271436039c76491d7286a122c03a8ec492fb02cc2ae85650d42171400c85470a86215a4bbc36d06ea25dc510835107c125de0db81b907b208023d6d4551d4110fe214935e838302cc1bf836d1c860704723806d0f5a25dc1418e6b04d610fc72a837f06ea39bc153923092ef1a9c3d648fd85264c1c07647ad81660704723806f1cb601b472a861f00d63934721804d004a399c3d682931cde23f472f842710d639dc31489770c8e4a8c73985ed26b22214082921d0efa104c1858503217239ea4bbc8fd1cbe390c2b7837f06da15741418e6b090e09ac48bc46b18451f9e0d584568f5b391c0368e55009a01bc72d861f04621f9c3fc89171cd600643d6495b8222040a0e0ce43016600640e08e5b00ea3954148895b1cce3c843f387f9122e39ac3d6c7ad0569256e0e08e5b1d6e256a455c8ab0279256e05981c11cb601d472a829106ea03741bf82a51c860db41418e6b04d6306248bc26b056920a623d828283830704721837f06da06e4414827d1ca2099c475cb6501ce3092414cfe703820a5473780b300e2393473183e31c86025c06e804d122e399c30981a11c96047401a88fd1cbe0464246842711d620a248bc0b300320dfc1b693410d3e0a0a0e0c1c111fb398c72180b300320dfc1b6837b237e11140d092b5050639ac7258e7304d64ccc4ad8e508f5b09744bb41c181663f9c0e0823500e2393473183e31c86025c06e804d0372397c08c848d141e23ac53a80eb02b21eb43bf81a1006a392a0e0c0dd0382397c08c8f3a838312840598fe700e2393473183e31c86025c71f804d0b7e0684725811d006a07043bf87ad01d6125c73786a91cf507060d881b70372081c10488fd12fa245c0e085910b5e0744409886e9fcf398c20280dd0166065c03b4f3b891a294a4bbc26727b2394218ec031033e3a0a059c00901660c744aec603007e11248b547fba3763fda18ec0b30ff60c724a6c03d28551fee10687fa9057099c82f431d863a467418e810f016511062b785650aba15ac74a826724910c761b6837f287609f40598441063a20ac133803f2851235676882911e9920ae78a82911d790c76220837506fe0a9418e836d287609f4059882b0bc2257413390c31e3520ae05987fb837606f401f802a88830dd41bf82a501663a347408291037606f401f893700550c7618e837f06ea110415287fb1d1a3a04246829118751fee1bf844106da50ec13e831d016606ec0de803f005624d44a68267091a3af23d2c9e7144a02c450c4441a85a02ca18ec0b3037606f418e820b007a00aa18ec31d1e8a3a64059837f06da0dd413e905f04ce043c1528ec9087b0a4460c431da33a3d1474c80b306fe06ec1b68375037a0a94764829111aa00ac01e827d20be099c519421b85b6306a059c21b01660c7421e844100121aac7de44ab8c3e494a220c44109563cec4bb84a3043602cc18e843d001215bc0dd85650aba15ac0de91e10d3e21147f392491f1e099c3d2882b0ff53f9e2b785650aba15ac0de81b900aa122c2468f3123ae099c083807f05124a5a422c8451d293cee0dd81bd23c203ca4bbc4ab063a3cec74a842904360024059843d24a6185c4bb4f3b843602cc18e843d00120dfc0dd836d037a478413e86ab037a06ec8f08c2504ce3cea220c44109570c74059821b1ffa10f2220c0090166086c18e843d0ade06ec2b2855d0ad606f422084291d2a4784924826709561e943fbc69f1f1d1e960de81b9287e0ad49608ec4895700bc3fb87fb0f4a0cf4a264441843602cc18e843d088212ac74a484589163aa2255c1bb037a12ac8f08e8889570154004803300fe1e7442284ab12ed11062208fe706da0dfc109827d037606f449a8c23287230827f3c21b01660c7421e80090ade15942ae856b287649249af87de9ddf15bc1bf856506ea15742b581bd03720a9ca1e44ab891612aa220c26704360024059831d087a11049af943b0fbf1a7c798444184ce06ec0de91e11e3510f67508e671f4e3e1c02a8429005e06ec0de81b923c23ca4133807f0d121e742e387f924a612349828ed0863b02cc21e84411cce3a840de81bb23c23ca4133820d00560124777802d1f821f7c78588270f36474418e8f6983563da27e8c6a11fcd110600491a708821aac7e84ffd8d4e002277ac17d035d1a9e3558e7a887b1a9c21e80091d6f17e49b48e6292ef1a7c75447e380fe490c07646a78d4e3a340dd81bd23c225dc07989491d51) (q (ReplayFast.packedGroup 6 0x414309842b24a612340048f2112f21a8c7a240f380123b4475080b3003212cca238fd11fb503a672080b3009a00241bf83750372491c07987ad00fe1e6c3cc91d1243a11041f1819105120a9411a807101d23ca47508ed11e16080c3448267012e1dfc2e38b6502b6104a074c3e301660134079807f0f321eac90e86130826225475e8e891dfa025c074815b02c224fc3bc44419f0e11044318f1a91d74c347ef47ad816600643d688d1885612ce25984291f4d1eb62128f871d2a10b47bf86a31f2506469238e410166006403c800903723a940c884b308823b144758c18896710ac8df8fc083233904079894d0ade159403c8ea5248e02cc02681b70aba15ac03f8799243a234425981911daa4922259ca1b159a306461b84bb09660e5c61f91491871064692380b3009a06e43d6819104ce23ac7684ed59d7a4aac79848d181e6309446882670f59253603c894c9d4b02cc75280089c8302cc03c800900de3904752c11900f701ec6114e4181660064004843526ad173e7648f071d323d14720802f012e173a735c5ed0d823b6a720c07f0fe60c7264fd1b70e75256e23d91d2929b0024351811900f5186e7a282911d911726021860504f2089a0aec1b7037a02cc0ae925a881f044c04380b28573006401d80b284bf11fc92d415d8ce60342004c15d1f5600242228fc4801305747d580090032097c15c8ed500de018c0358f8b1cd63c342158fd71f8a0f6c2fe889b256a3a942008ef11fde103c01784db023a3cb42fa82df0b91103e1ed837f06da0a0c99942b981ba0ae47a88009003205747d5837f06da0dd41528291143604541419333283e306215cc25f001201d40338f8b1cd610ac7eb8fc50bfa189c9b6425f801200640ae8fab06fe0db4511811505063084999941e845f0a44187903d248608ba004c00902ba3eac08a815d1f5606c6022847d24b506961bf836d036e06f406980d7008609fa0aec1b102ba3a940d2837f06da09fc089894c8363256c76a8e6b009e0694796803304be01fc0d8879b0f323db48e8921d00223fbc15c8f8b091a494c955840f0c363fac2818ff5261e3fea15cc1a51e5a39ac019895b1daa013c12f807f0f3204140ae8ea506fe01141ba90491ea20a947908291186e10e47eb425f92b63b5402781a51e5a00cc0ae8ea5008a1094214842d1f163f5c7e285fd236a100477884f324de3fba0d8c15d1d4a01140db837f034a3cb44ad8ed5009e00cc72081b106ea01fc3cd87990f3a474408287f9193e3e2c8248f51054a3c8496282911fae171c11782b9056a10e410e82bf07160ecc12f8b0110261f040e35049837606f410680750055327e0d28f2d0066256c76a804f00fe1e6490e848d23e2494c955840f1ea2186c7f585031fea3fec19290b8993b48ec90c495b834a0574752837f06da09fc085894d836e06f402280d0834b06ec0de91e1034a327c78641a592b63e2c4a681a51ea20dfc1ba815720923b5424682a5193a48fa824c0631cd606947a8895b1f16187c026894d02ba3a940dc80010f32041411882891cdf042c0814c9f92b63e2c4a681a51ea201ac8578ed4993b0dfc1ba80dd091a0a4403b82a5011234924adc0731e1a01bc76a80691cd601344a681a51ea20dfc1ba81b9054a0a445b38c37082e30f40b09300929b25347358429085a3e2c64e8fd6929b50ec212815d1d4a010c1b6837b00d23e2c2138fd71f8a17fc44d92b5045218760d68302834b06947358067129906960d281bb037a10a47c5807523c1069630e806d00ce01d476a895b0c4e06947e2495b9f163f5c3098e6b091a1284638925308ae00c40d08ef08c3b06f40dd820b02ba3a9410bc0430055057605382171daa187464f895b1cd6085c76a84a1014e0024017805300fe1e6490e81050f3608142b7855d014e121c0db81b900de01ac7c58f0d07c6187c3be841302c205745b88aaf01561dfa721c54508ad327e7a8806d016518764ad8e6b014e18724adc2171daa029c0318008842f029c10b8e6b12b612347c580690011256e4ad8f5101ba12842b7855d014e121c1bf836d036e0dd414182a505222c1469780b1193d256e10b8e6b014e019c004421781ba12842b7855d014e121c1bf836d036e01e410b80b30506046403a895b1f15085e05382170c3b12842b7855d090e10a42168f8b1fae17f49b180190011085e04b804f1ea2085c786802f0fe6173e3cc82910b9d0bce1798500842f3d4402782170fe61e6490e92af1f16187408282330616390a30ec6150c3a3f5c7fa843924ed085e214842d1f16085c7eb4e438f32487402781bb03724abc7c58073031a149c0078083032a3db22e7c2050f560414118822f01d2173c0ac877898cb151c29e841a92b7123473748cd8b3a0762422c06f28611f9e72188cd06fe0dd40dc80b300da0a9c4ad8e430166018c0e0806f0fce06aca2547e78372390c1bf8375119a02cc03682a700de040c03181c100d6013406e865318ca41243f381fd035600043cc81051292211461d8b73190a32041da859d27f925267d780ed1e892116422802f1f924d7c4a48f408fcf15941ba87630d561f9a824c1b70aca0dd40dc8c3516da2b4c63383c12422166c3e787d522be23048248c6f0ec61d9c636907b87361cea824c6851f1e3c3c7aa886b0ead3ff60b08ffc98cb0d046324ffd8e06) (ReplayFast.packedGroup 6 0x3a2208c1b900da097a012c37f06ea06e41538e6f095610149298e4d1d6e00947a241918012000434f847f001200040c884110c2e1aac80244118ade15942ae856b24a610448eb848d1f5e11447e444118916125c76484511d99064602a807f0f320414059806d0822064424580ed1e8a11447a4419180aa01fc3cc80b300da12ac03581051eaa3f240c88f0e8957185c30f8f5488ff015403f8799020a02cc000807900121a7c220847f00da01ac4a48217020a3d547e48f0f0c3e06469aa819088ff0464511444180121ab400044118956494c30b8f54863b111c9ab425f8216495a122c79b0f32474490e84110b8e185c90c8f30842f122c3d341db80021a7c004402580a608b403f8799020a48740768949255e3e3a002c019008a02ca000c0090002001421290be800b00040028024821b082c10b4025801206ec0db81bd0c06011424290bf0806036492d825d04f23ca401980251e9a0834824802b1f0e0134036807100fe3b44785879b0f32474490e9219255621a42fa8fdb1fc6508c4754025806601e4029807f0f361e648e881052432171c2fa886d04623f7c768828909e604344228456800b0004022800100121214002904903b600040db81bd01b2496c12e802510c61f8419e807f00a6013c0858ec0804b00240de81b701b209e48248f1500a601fc3cc810510ee009490b41db800a000400481b7037a00b40198485217e036421b82791e4500960798289108900160008079001200940ed802d006600c400284a1090a06dc0de80d904f23b9430190bf080613d422b400580f200240db81bd090a036413c8005237e3c8a0edc1db008a0024122848500aa01fc3cd91d1001206dc0de80d904ba09e443186a320bd091600481b7037a3dfc23f825f021a0364762825d04f2013c78d807f0fb6218a0edc045048a1e6c03f804d00aa013c0ed810b1d8909168e884a100f200242b781b70aca15742b581bd0c06121485f840301b2115c279825d04f2218c9248f3500aa184c85241db837a06e402a8053009e3d0476282a301f903ae431921f082100960008025041a09140ed8f8f0c1e00240dd81bd008a00ac075804d0c9d076e00481b7037a0154309925300fe1e6c8e8831d008a076c242886304ba036218ec009092e122c44a8045090a06dc0de80f301a60364086827920bd09161068009037606f401680030066076c0759445270a03ca075c56f036e15942ae856b037a03ac92441db836e06f40758f3081e706dc0de8ebd01d7121413c80d8804b0094029837f06ea0a9c00080eb01e60064016807f257a3bba079c0eb00a600240db81bd01e611fc12f80d9021a09e476b8f3100664af403f40f381d63e3c2b785650aba15ac0dc8faf215e39bc8eb40eb80a600240db81bd01da23f43f5825d067a01fc01680e9890a0362012c00100123d0444a85c91e29000600480b300323904000806d004a03a40758e8d1e823d549af8f45237e3d22075c0b3000201b401280091c8203a4079806b009a18540ed802f00623a5474380eb1d523a0c44b92bf0bda3a441228eac83b702cc026807f0f32041490b82930166013430a806b1e1e3f2495f819183563dc2079c0b3009a3a847a68fdb005e1f8a074c0b300321eb407484b31f0d03a62158190804b0024323867f01660004035806d1c82013400c86a30d4203cc0128f9b01d20a2407a869711a202cc0268e41000201b40358f9b0bb6076c7508e8d01d6184c90b86c1020a3ab44428ff883b702cc00080dd009a00bc03f879b0f3248740ed8a231c8201e422b80b30032002411482270ce63fcc2a0897683b70f8c059804d036e06e49238a1913fe1e945138a231192279c51880a90b360fa41e2877f145204d426484e1109e456c8ab81db10d21d5a012c0b3004a002430185e681e70024351862901e63e1c74a8f411e063dfc7cb802f085a4a4c94840f3801203ac01780f309663d34785886b1fc503ce306842b112a01fc3cc833d243a222c31c85ed01e63bfc78388a31e2103ce30688691e723d6c7e69009257e13cc7bb82f5280d03ae7508e871d1a3ac4215886a81d3002435080b3000201ac0368e41009a3e6c074802f1d423a1c746842b0c264afc18e8e9081d302cc0268e41000201b403580090d423e6c00c80e909663d34785861f257e3da47e040e98bbe00243508647016601342b283750856184c03f833d11161a7431c87610bda1b0480640019c8202cc026800901d200047c38ec51d2a025c0c887f30f321eac07980eb052a11047c740f381660064079844180121a847cd4191885a06447bf40f39d8a39ec0798f7e832310944ad40f3801246fc7c14001801203a472080b3009a0064079842b0c260644000802f00fe494c3cc833d243a222c3448ecd088246fc7264441809a01c475c88691dba184c00486050cfe191c22092451cd64d62344c0b300e20024246849708823c1c3518f0e8883184c02684130a06002401288690d1211043518fc88d1308b4a1180091f5e3ee432392a31f6a1c947b1832521723ef2220c019237e0022000c6130856002474080010f324874208848d1d3a46fc74c4191885602cc0268009032200bc7408e8d0f4242bc75486a31d310646059842b009a00242b785650aba15ac03f8799020a064476080ed23ae1a847704191885602cc026807f0f32))) (q (ReplayFast.packedGroup 6 0x171c72a428782e60a1a7a8c06301253b460678ed09e9b05b49ce4f4989821ae27a2c539099e4a121b1c0a723cd0a5e1b1829706313d061e081d89e73457c39d4f3583760b148b34f2d87363cb40e24ee581f63b92798c21f02920c12796d19325053ca61a38b2a9e4712c49974f1b843e497278ac07104813c4637583029e1f0d1c62f4f0d8fe60c12785d15d03b10ae626282b89e0f0ed41db8ba69e070e8c1bc82e904f921e639f887900da0642168c2d110f201c40f14eff814e21a277ec34717993bc61bc836b06fe03ba777c37906d60c02772c0f900553b8609f802a9dbb0b1c3654edb86020c0c02382269daf0b140154ed58746459c8c282c70bcd3b462c181cc9d9b17241834ec98d9a0c1a733c70d1ccd3b161538eb70555096e22f846104b53b061ea87310e1a1c1c077d18501de0e1275ec3b707662f3275ac3b51d693ae68af822e9d6f01b41214eb587663432758c19503213ab616383849d5305840e94ea58bb6175c38c4ea192f20c1a74fc385230a094c2f34e8787463a1a74ec22105013a669358e9900de115a74cc06324d53a5602284028d8f1b1c2f34e9180c60642746c0a104b53a2610f82809d0f09fc741c2e507093a0633f8e7b8b520f5c3b24e6f82a20732735c69b0bcd399e38385e69cbf094c9b94e5b876645d272ac82307b939461db81d89c9b0ea406782829c971a649b94e47879e0e12720c2530ca138fe0b08c398b2e075a611c3a302a2033c0e6497986f20a124bbc2e90509257e161932a92bb0e8c110894d849e09fa4a4c6910d2a179a49fc583280123ae1de933e91ab1cb48fe47ab8b021eaa468c38f283123261cb91488d1b109c34645f58c264d62065c607019502262fa808891570f449ee48a7894a4f2a44bc031104d21de2ce936e90070f9c401480187ce200240ac3e7102913361f384cc8fe308243f842c184120b023f7c2090fdd1ff610487fc8f07081c3c1424d840e0932436c3972839193e2ce864e8c2f0efc30b48698736071a42ec06110b921162ff82288fef43bc38f872321d91fce02593328fc716149e747df889e4bba3d6c075114d089602582248f571cbc23d8473248246c23d3c3c522b6455c2ce864f03ae1bd40ab852c8f430f748b9941c8d4f474c85f827c829f053c0e64689852a4f6a327c3c50ea5186e1cd87c322be07149c392828c2f165496f460f8b420f443b045cf8aea12d42e240cb87f6160c06545c78b3a456c8ab81d706261d4a270c58f0b6112ce3b792068957162c2d844819d3e3a742b8447fa40a075a229c097006a22aa220c3bf231910462d8840fa3f61d4a18ec5a907ae1d8215cc45b0aa509160ba83cf066908c615382ab01364e12117c38f2611076e3398282838319ec3a441b187aa1a5c3af419187ae4a7a0aec475090215c2086c60126cd03ce0338631246d03ae0dd81bd021903a628b871681130b7c10e407b8032107a012d0a70461000e0358106800300040018e63081e002415c815d0116000c01280b306ea019c1bf8063054a286c03d806900122354511895d0c36109c7c1407b804a002434f80b300c60dd4033837f054a50d450d4025857201ea001c1a9004a10dc00140258002009203dc0e90011000e0d480010006009600490bf0381000e0008025038203ac0018001004a395472d81c1084a002472f8045215e03a40858e46804b114c012800901660224031807a804b009400440038012000c03380b3004b00ec08980e88007000c00081c1004a03ae25e81b0804b399c72d8613041a109400481bb036e06f472f8603008a1214015840301b2013403684f504ba09e47238e4b1ca2123401c80ea80070004004800308aa1a9a001c00100120dfc2b2837506f615ac355869f0ec6000c3138623054e009405981c100c60194299833f286a06e45b38c43187a3ff46194003801242fc00140e9836e06f406880058ce6034a001c00125e20702000c009037606f403c8001000a000c21280e9041a1a7c35690bf005601b471f40e98012000434f8009000a000c074800103b608bc0798293032108be7a08429237e3d120edc31d289506460048005000603a4079837f06ea0a9c212800100f2110485f889b016601340c8811900d608bc3f5833d03b600bc0188e82845f03b44a484291e81076e4af8429104e3c0a0c8c1b90206294c75b8e4d092e3dfa079cf8f08523ebc8df8fc881d3000403c800901d202cc037869f088238fa074c003084a009685f80088007002400086ad00060014004802501d203cc2e48f1b0066076c7c7820d001206ec0db81bd090a00ac06c804d00da097403f8ec50f3a0a548a340f3804a00242e480e900063d04029800900023c6c019807f0f3204140c840e9804a00049718008804b03a40028003016600940268009000201e474a802f00fe1e6408280f300da3d040c8c0ed0fed03ce1bf83751d8a046434f8f8f1d6e0aac98f40e98166000403c806f023202cc004869f184500960268f7f1d324124039806f005e3d1478385cf1d9208bc7b140038002000c012802f00121aac75a4003801200040028025063a00cc00180e920be121492d810b01e6123497d87de81d317240044025800a0004004831d03b6064402a8405000a002401285c9082201fc3cc921d01d2393475b92ab1f5d03a602a807f001206dc0de824504ba) (q (ReplayFast.packedGroup 6 0x511600d9444a95b006c00c80fea95708a401185db05991b1e36385708e371c6c3b053eb8b4a4faaa54c34f07c104ae09594a78d920b3218dc3bd063507261c981c8a94b06cc0da8ac4a84b509445d4ed187523b420a7c57f075203240a753a987264ea2a51c5a7254950a61e69428a9431b4c6c2549f857e5232a4ec38905c515361c7873a82cf455c0b3854d258d526e26a8570a44b18bc9125499877a0f146dd549784920e443ff5495872a1cf2a49c5df2561515606e945483830eac0e0549187560e12a11d423038952361c9948ca91f181c3db548da7a2507aa45d17f0cf61d643858e5f241d52260518464a90b0f5c39881b9230a52148d85487804e008c08054858cca485aa41d2790a0138ce36b8e32a903194c14046c58d8a1bb2a3fc179067151f638792a6a8f7033413e5479a802207aa3bc671279e1d12a3acd55071a51cea0e94718df64e1aa37d46f1ac60d1c6aa546f86920d146cd42e1857e0b82a36c3cd232d4cce1dc9332a8d7009c00e80d2852f456c8ab8f8682d70e24a2f4167857e0a5a005c16b0016059aa34c7c3283d519ea0f9193277551961cd88bb1186518e3e88e54a7a304ec9e8546185920ce216bc8a90f820e4c0e282d725050a5e39686fb052d517e1dc945d86920f72a2dc66f0e85516640e915727294ea637d93a8a8af0994409545582ae1bd433f9186a8a719fc157545182ea06429d4c3bf068a0afc0da859d0c9e21dc93388bd01ba091c40893a90549513e37c80dd10ed513636087149ff30f447fc544b82761b5c17154478c4a179aa13c6cd284d511600c8100a5230f3c94854418d82501c38a543da42233823e8c39b0fa113be26984d105990a7e14f84ee8f1304cc09b8788a87308d4152543585920e12a18c043108950b69829182a8573e9c4549176a853456c8ab8fa706f23e1aa13c21305c1509640382e0a5df4bbc8bb542385be4a0aa0fc39302760712a0ec3b307b950061cd87c322be50027c3c3c51f0d38fe1de8e3ea833175c376540190d2464439d53b1a67a4ec29f3c7c303891f463e1915f038a0b74941431b82c2165c18d87d103ad4f762fd86eca7b30f241f053d1a3420b8a9e7c28304fe010c9a953cb8086010417f53bd8ece3e2a8f8d38d23e236ea9c6c6fb0dfa38ea9c3d2ab103939ae34c8e6aa70b17bc10e536f8606011c180536d839641d206ac021003203522e3c3bf0b8e1f029b5c59d078a075a9b4c3a70dce15f43a55363878a171a466c3c511994d86980803d05fd4d7e7d3881ca6b7105422b5359877216641ee87c9258d4d5e33f80dd05514d462f185dd0e314d061118304a67f18c438c53339f7a1d52995d3970f9d4c7e107820d054d4c3e8ac8752a61b0e94737815120e94c1e9ed83c50b3a4daa982c2ab054e01b492b530185fe4afc11352fb80c6495a96ac73525a906160c2817f00554bc6971807105490c561df859d0c9e0c540eb51bba3761f02977c8a90b324f42756c7331d594b8e15582a50c5a090a8efc57b23bd13be05084eea5bf161415692170c8e036a966d2111bb94b2636091950dd5217e42f850aa58b0c0c95f92c18d861baa83ad2bf20ea0bfa12dc25b090d3e9e2ce83c522b6455c7d352bf85fe18241814e478586391a95ec67f0d754abe2c0866f0e954aae8ab864ea53f06248e242978776455c407829710254a5e022927ca52b169c0f15293a2ca4a0a948c5a70312078a942c62f0e2949be37e84c502c2143a92dc6310e2949263c988c0a48f0b0c45550a587964292920ce8d0709197e347865e929b19c44a6523fa2e60f7291dc6fd098a11fe2cb847e907f166441f523780c6019c152523182f24f1a90fc37905d609fa90bc31d01b618a4901520d87460bf413c81cca40b1dac1f051fd87461b9433b87448f070e6c0e247818f061e028fdc2011ec70e8c7b14fab878a16747d593daa3e31be46db51d78ad615942955049878a41227b8c39b1ee147161618334a37716649d04e9180ca3a42802c39b20093dde1cd8f76800b001413e51b58df621da611c57f184546763118714a31b0e6c0e287cb2779136626c8570a2d7165c1e2861702c23eaa8a4c3c32729451e1748384a22304c40d74f6987363da2877c03b04f9412612782a5232e037433f9049119943b61e490a4a1b74e949f3875ea173019c99150af85560a9431690a780ce090a852c76f07c141268ac93da9fb70f547ed503d87a6459a4aec66d12b940361e986971f9a3b12737c57f1cdd4026235873aa00b071494181311d910b462d483d705a13fee1c7917c9ff31c3c3b24ff58b3230027f7c24f074e19c43a582f504fd3fae37a864e8ea30e341c58af4852f0a5c3a8465f8cbe4dca4bcc3a312f20bfa7efc55527dd3f6e34d86991da93f5e33982809fa320748ad92111c5909161e681b902ea09141c2829b03213f361ea869b054e21e63188e7a85a321e41688e7a8e9319bc3a447278c6e1c9a7e4c76716c13f162cc93509f7b39544614fb9a55214ba7dad1af0a5d3ebe0bd84170a5d3eae8ac81d69f4f193c86d81d69f3705341628f4c9f27064c0c882009f1f084476b4f8b8d2e036a7c3d3db238a23327bfd15f27193dde39d919310d13dc68af87c310d21cec0538653268d3db62aa93b29ed3457c3e183a30c3621a439d837926b53d8e0a28ed09eb71cd412983849eab) (ReplayFast.packedGroup 6 0x1c7c7ac44458c16210c7a384450b96256c74794211ea5210ea508f590bda10ac2fac8430be94a1639987312509576e31785170e255766305820b2bae17b47e555d7abae10b431c55d78e6a15b41c185630ab63e047db92250e3e3eea790cf2101da3ecc7c081e11d9546fe025838106de46faa50c7330e5e5282aeac06f02011ef631c87bd2b41574e3cc921d249a140c38b500b8c2a1ccc3978799067a4874445924d0c721bf42f6900b29430bd4a5052e587be49c28dfd2e5237e0a0aae8d5bd0c563f7412e86189a9b35346c883451ab1573e28d8712a88f1cd439994469d0b00bc0188e84ab831cbc38f95c11eea13cca6e55cd89e61baaae5cfc308563992685c38106ee0a9c3988f431f220c441498d0b0df234428cec7330e624672ae4c52b0e2d571e27b86eaab8b3df43919012ab7356e47b355c38c561a72ae0c7231ecd56fe314869cab7b1cd4399820b0c16179aaddc7231eb956e63918fceab6f1c8c8054ecf9e963c8476755b58f4612bc7f9402580c2009202cc05905220092ad9c4bf096a035c35485bf20b556c6134904aa9f3019ca7c55af8c0e4582012c6150049565e1dc9596ab5b12dc33986b89fb71cc47ed54f5879a53d2ad5c84b0b6156a61a3941c8fb71f6c00855a786f60dd419a55a5a06e44342149120ab470c2c082877c816b09ac05a55a180a60202926c61f24993ef67de93beab3f163c9c093beab3b167c9c5559b8abe1712207c58f081d45862b9853522c156662d691a92505565e1c784e1082221c443d915f104656567fd872107b9564e161834d26e956464508ffaa6e70e249b9558f8cde1d9c3a1558d87421dcc3a4558b8df2447aac4d4c31041561e1ea875eab0b189420d53738b6a4824a2f46638cc64dcaac1c3c5272956061c4945caaff039c9bb53c9a7761b6c9e4557d87260712abdc3c3082149be2cb926eaa870e34aa14ea9877a3aa27a6c1411e99392e12b8e4a9f8b0f0c7e2408980720222abcc37f0002194c1b6828284634c7c1185267877e499a451c061114555de1f8930b005548fe1c6923ea743163c9d085b088431464210557587720ed41d98d10aa670834a9952c18b0e4b0286bc3010b9a0bfa830d0d720c20a4c8395573965a502c5b15571873245f2ab7c397038d55b62c7859116f955ae1b38338aad321545745543872e550aab3cccf281632da91fd23f038d4d0e09f93429827163c2c8858b1825559621b8548aac7163c2c88a16aac3464c42a555f8f8621a405383a305060de430d51558c3621a41bc9154a4430edc910555d90aa28e252bca57140510860398420aab7008400c80d0a37346e42d955598c66179a74ac5010dd201141ff4485890a3a52aabc2590ca13a8675083fcaaab175c21055538ace15642805551872e0712aa7c3a70e954e069c088c0881f103c2d953a1a74221baaa6c58f277d552e1b88367060154e610595389e370e8c13f8f1b050555262c2874aaa8f0ee446a554586f20b0c762554387363332737c3a51cdd221e2168886a617134c985550b858e542aaa0cead0e29391e0dc8e468f430e5c3d0553f8ce24da290fc3a3043e3cc490f82feaa7b029ca9dc38d038d54e6107827eaa6f055c29755358c0e4a629a1c4d7268505963cf8164aa6718cca0d5531878a5122a97c26920bd54b60be91c4a0a309a41339050aa57474c1fd91ff0c0e0c12a94d5030d6d549e2fd85ff0601538ea718a80aa4b055c29555238bfa1002a90d1a922f9547e5238a5d05622a22750c04b1d412ca637d8b28a43f0e8c90f551d87be1dda962c3a7281a1d2a26cca312816287a208c58f08210b1696282c509b140062ed900089b30df416384d8aa3753f4a175519940227944368a0caa2f2f54a8acb8510da2ae2060c0c10055544e16183d106694c2e162930aaa2318144525343858a4d0a0eac59127f60752a87c03f07fd54364f3886d1449295e5258e3f14ad542e3709258aa130dc492c55078c061ada74fc3a31d3d541642884dea97b1354382852ca97352f4a5c4ee180823b8288bc7c310d940ae87e9117085640aa99bc3a3266d540e30183fa9d2b180c74a52c5834206ac962550186e20d9c18354ff96da0d1c5b554fd871a0e2c1c78af6a9f701a4a7cc03d012546e68dc81d6a9ef16449fd81d69e170edc78554f59cce1d92a79c03d1ea13a0e1778e82a63b1cc4161931ca9e307740d754ef8c0e1baa750c3a3008a012475054eda9ae2822a75c37906d60c1aa74c6050609539e0bb853f0a555396035806d2389538e52882b11479538671f8a6ea9bf52ec5104ed7a30a3b5c1c250d7852a0a4486b54dd8bbe175c37554db80d6018c0d754d9845e0e3c8ba54d794020ac450154d58b220edca69c5b323720762a10c02f284153461d98318a99f3be40ec54cd87825122a65c347170553265b382b116c9531e2c883b727f9531618186c11e234afc78854c3909616d2a5dd4bb143553061c5838f148952fe2c5850aa97b31b41cc8c1ea9770ac450c54b998d24c246364f87a2ae456c12783cd1f0d52dea0f92d71c7d52d6011801902a952ce1dc83b718294b7e0dc92df03c552061cd87c322be21a439d80a72901523636b948ca963462c39d54afa4ae0732a50c6090dd938cea508e331b15528636a94a0a5bf04ac1c2432d87ae06dc39883ad230a4b7a095c32d0255))))) (q (q (q (ReplayFast.packedGroup 6 0x26e03195bd0136189c31995da8137018c3f9825d2b7a026ca508f891e86188402988fd1f21026e03180252b7a18340d182050b92026c74b8f611e8600bc44e872305263e643148f90813718dcade860d0fe6097430581a30e6a15b41c185630ab6082c912862b0136085c7b98ff11e7d085eadd80530e4623f480142058fe60974ade8f8d1ea618ac02988fd1fd9018e20284a12b7a182c39a873300c6189c922820508ae1fcc250932f23a5081610295bd00c618c439a87330c16491431386410d1a085c80187231ee5085e34684a10346111410b923309e63a1424286b68d1b00947ec8fdd0b9210fc7514641840a1cd4399860b00c64914ade862705f60bd40848fe9200e111602a8025087e1a342f68eae840b101425087350e66182c03192452b7a189c01282fb0fe60dbc397873106fa39b433986bb23a63fcc22b854109e613d43bb83df060504262e092e480c7068cade8063040a009408486210c523f647a78fe50b92026c4514109804a042401295bd034622e47f68fdd0b92188c2229003005e228a102c38106ee395c7348621054e39c424582930c763492031c1a300c6081472b88b91ce1081631b84052b7a18d401281a30e620154102864100fe00bc22285c9243519063cc95a32ba5111645c8eaa840b0094084cf531eae172421f8e8e80c756f4314806302123d747a584450e463cfa084d5bd0c5200940cc81a3021256820ccc6370c1600c404d85c9001e3bcc39180471edd0426ade86290fe609740d187990f3a041490e87f90efa493415d83470dfa402c7bc409b8c1600bc74280471d25018eade862905f639e43918e5905ea578a012c4a12b7a194c726889900c6572c72e87f30ca60e041b782830346182cade8e4d1132018c73485eb0212026c306872f0e6210140cc8e570c8200943148639051239e4442886b040a393c06390ba8333226432984a10c161cd43999558821339a425087350e66392402c95591cad018e44c87f30ca60e041b782832b7a068c0848e010c5a018c0cc8ec71f123d0c2f58058833338043f9865307020dbc14180632b7a18a431688990c1a068c550848d1d863b7c76985eb0c7221ac4428ebb020a06647674aa1ab7a3804314862d0fe6194c1c0836f05060424031811303260ddc1c082a50ac60df42b481e30a660cfc53a8ed91e760a445078aa102c23c0276ccec31d760c5c76f4e018ca62264a18406385f6012c1be85690416018a084c7f3087653ec06391d280c7018c084809b24ae47841438ee1025d22663f9865307020dbc1418e4d2b7a183402581a30ac60ddc398837d2bbe188431186270c82113c3ef87a3018e024ca798065254e078c19f88991eca12342458ed8913338047038da122d62f92320ce5d1ce2395c320848b0526226489d4eb38ac60ddc398837d0ad2064c19a95c89c9b194c1628e4c9d273a8c75987231d25393625095bd1c9a577cae5c62b0d6d39363f9838106de0a0cade81a31c9a18ec8e980c7144539363f9838106de0a0c0538079094256f40d1872f0e62115c35b91d30d2a393456a8c71186e31d463b839b038e49247e255c187020dbc1414f81808e1402162cf812b820bec2b6838306de158c2ad872f2b960fa416255cb9f0215147f94f8186de1e8c27982fb06fa3e02ae0c53f0a721e8a3dec6150f7954769548f5292b71c7c73c895b1cc950c625086b69ecb3d947c8426f9ec20ddc1be86230c4e3e641378f429fe30a4c44e4f65807a19fc0d1838106ee53e47a88f431d8e0abc14c8a4e8ef73eec3918f648e033edc38f8fbb12b63e92102d21d020a0f8c102877d249a1c04381877b192a195463e4eaf9fe21724757521b91723fb28dfc1a91cad342e399873118bb18c41928714908b14241898c5c84df0cdc90d4047808e09ba0d1c42523a610940d187a28bff065c29941a383465704023814d1089076eae58f84834757042ff842506de156c397873106fa15a431f862103b61724a1883db0d72068c28083030b8254720d1d5c1084a17fc31f86210c46189c0d191bf0ac60ddc1be856905ea13cc19b85292b963e646858f60ab9739942148fa483b71fcc1c0836f03b55706ae081a3237e10941b7837d1f120bec3d195cb09e63e0627a8f80ab83068c8df842506de0df417d87a3029a574421595c11f0957460a6836f06fa3994ae0c4f31f0306ac18142f3a45e39842158f8083470becae0808706ee0194033837d05e60d0419a95d103460c3c50f41a386de0df40d18f08aba30dbc1be81a31e950bce1b7837d2bc20bca0d1c1a325420c0a179c4250ab615a47b387a324020bcaae0c425007a570404951bf884a46fcae895e4abc34a84af055d1a9f657061c0836f0fe64dfc8e951bfa37e5286aef820b0c1650847a795d10fe546fe21687f32b7a579c391871f2b8252847db91bf1f95579e2b1820b0ab61cd42b683830c1648943f98fcf237e3eea7ffc7350ada0e0c2b1855b0416182c3d1922509e6400c38f8ffeabcb082c30585630ab61cd42b68383244a39e4aef8e69084a1e8c73284f32bc71c7c73a55dd9ce2395c1c083772bb957860d1861cabbf082c2ff9446abbb0a9c1498c32abb718c47b08f890e463e62aacd2450d6d508639a87332ab13d6639987310c621c4a4adc7330e62576a421c5630416182c2ad87350ada0e0c9128f5d2942) (q (ReplayFast.packedGroup 6 0x941c0836f06ee3c747a186a50d560a9c7c8827f1f1a0a4c1348c188107158c2b4919d01060c9c084852a81071ccc39880718c461c4a026cfd5035601347be8071233a404c390900f22ea3f52038cf7d004a1ccc1b7872f0e620df47f487252b8a3f5480787152592175c27b404d809a3fa4038820d01063e7ca108f7d0e4a181c807404d80e2020c7cf8633009a0ddc1be8fd523de108419c408380e2083439a873301063fa40c5c6270bfa179a041c40500e23df40128f3d21ea39fc01987330ac60ddc398837d0ad210ac2f780831e260ce404d879b23a2227c77d821c810701c419995c480e30c2c7be80251e7a43d473f803306ee1cc41be8f5f066e0cd493b8f9f0efa1f948e88011201e3f5477d851b043a4b442f78fe8809b3df40128f3d21ea39fc01983770e620df4026830b010601c47af8335031601cc7cf877d0fca4744008900f1faa4b4477d93851fd101c602680251e7a43d473f80330e6a1ccc2b183770e6201b403a8071047608d40f18f9f249e17f47f4842b0c2631dc61b8b6f22b2494a041c37706fa51fa026cf7d0ac615a4026807500e23e7c7898083202614cc42240838e661cc492d404d809a404c04192851f3d020e7af861f009a404c7be80251e7a43d473f80330e661cc47ea92b5201e00443ec810510ba4d54789806b0a363b8c38e82990c52401a026cf7d004a3cf487a8e7f00663d7c02692cb010543d67ea92a121ea4bcc39983770e620df419b83350c46573a8bac0250e660dbc397837d22e943d69508fd5004a0dbc399872f06fa43d48bac5fb22ea4f7287ad19d20263df4390900e988b31141a38c4689ef49ec27b82fe9df7009479e872f059e0b6c16c900f21ea3bea950cfd525423fa47be8725201d53ce2eb8712a9cb073428080450c0e11dc1ff5439879a093c16190bd1e6a06f4abc93cb00565394a1c54e786f20dac17f47fb84ce1fea060c0b9018152c6302936686af0d5c1ee51599f8a456490854a1869a4d3aa2fc34128515166411943f871a56a2a18c3cf02ea4f7e1a69370a203101c88053838df24efa9bac4e124124892997c87109c14c1e30e942e9133456c8ab914f11324efa972c68527414936a63922d852a4e82914c5a10eb948961c68446a43b0f443b1434b878e0d2a7c0c3cb1f01486e1e491968187030c13e5207a7024a72902c76b240d0d2e1a59370a4031b54acc51cf804a54ba7ffc3811ffd46de8c58854a333009413e5175ab8e0bfa8b8c3bf11a945362d584c0a28b03749835143a9624f6a89dc78d0e7502ce08580b2a1f7473c3b050bba17643ec8a2872121e543ee38f872521f542ee87c914d0e46450a805c0dd2007029c08c4fff804a09fa7f8c0a703853f96a01886c9f330e5c13581c69f2b00941c0836f04fd3e061d092048bff17fc2944f7385864c027b7c5af1ecb20e443a4f61849e39e61ea8e789ebb037425094d49ea7163479fc4a50b653cee1ce835121493c168ad8e3e9e031b541ca91b722f93bce0cb81909dd719bc1564ee18696190276fc0a72add3b6636b91709d9f0eac33887449d770eac9c144e3a83e4e6c2714eb386921b541c78739233222d41ae8e549d5f03147374eab828e3b42749c57d1d0b1dcc33893e29cf31a5c1554e5d8ee62132727d165285d160e2c180c503992a861dc8aa09c9b0eb40e64e01844e0c1264ec3a706052a861c4945928bd0c6e15f83450dfa0c6a4add173038923f625293f491730f0c9d048a38772104244cc157112f1bd4297488990e2457c9dd48858aee16843b485c490d7462c11748438b3e14aa415c3c9245920a62bb859f0b891e7613390548f33530c459468d8b4a15c2320c39d21491876ad588208c1b558443645ed869a54b22e4c20704121ffa242c6d32b31111e1dc83dc888b0e6c3e1915f201221a2191c5a729cd0b162c685b0842f1b340988f2c835b20ac827409b80a2026a0d1c0550066327204dc033010101fe373959280c74e9c28040478c5e4a8a012c2c5004a3e943f9807f008e48cc1628eed2b7a18340d191d30892111c21a8e651f863e14018805501020cf444586390bd63f1c3578fd4808f1fcc16280630c16011c2ad85690a023fcc03fc47d08f65702031c7f307020dbc0318ff308fa20a2031c2fb06de0df49ba402585f60dbc1be8063004a01fc95084f50c3901fe04d95bd00fe18c43178eb300c501fe04d95b900fd06661cd917520f5026e01280630c16156c2b492011f0100967f9860b00c648a4012809b0fe501fe031807f089e11347e1407f80c6009417d87f323a61e8c03f814d06de0df418192a1013719cc7e3407f8f46474c031860b0ad2480402381ad2625018e30580630136011c10b807f294256f430681a31f123bac310862700623e447f88f4280ff085c305809b008e0bec17a8063094256f430687f304ba068c39a8733041601fc7ca8eeb0bda00c43de95d71e86222444592450ff20cf47c882b5287e225c1448ec71e0a0c8c9ef407f8416182ca10809b108656f431582fb042e082c30585630ab61cd42b68383244a026c17a8063004a128430687f304ba068c029819900fe0cf444595d9086e23f47ff421785f6026c17a80631cba39d4aef895b1cd1026e03195bd0c161cd42b683830ac60ddc2ad837d0416026c72e8e59284248943158e57066e081673c83112bb9) (ReplayFast.packedGroup 6 0xbe03490c280230df43988377005e0044084804d00a6079c0c581a90509014e93b833501d1013602681e7005e062c084801100b2014c0d482f303c2020c216877a81070df41bb8337040a396202cc4a10479014e7a3842d237d01360f381090022062c31b802f009a0e043998377054a0aec19980531d860a547ab86a90eb6145c02c40538e660a4402986a90eb6145c04143338dea00bc008804d004a0dbc397873106fa310c6208421060230c436a83330b8230fa199c58f082216c41aa952085770aec22141e7802201341998731005e042463b837706fa079c37a83372816315a0f3c731021231dc2c785b110de455c0f3838106ee55ec3a79453186d079e398802518ee1cbc63a8011009a0e041b781e704fa308414c83990ca6086c199c5c118e5086e2c7913a83cf079c012873118ee1cbc63a8011009a17040e5809918e62b54a40932e8133010404c41e7805e00941be836f05fe312421f82bb002104260c580250436079c0848f150c5a0ccc3988c77186e4aa463886851f223ccc44a8e70821300bc19981e70ac60ddc398837d020a01b40f181088887110c39295b688873dd438f8f78887b325c65680e717010cce10d818b25520a16179922f047b13dc02680110b7a00bc012836f0e5e1cc41be82bb0d5e0c040d0843f18a2314c60d8c4f0532163c23e93f51895079e026802f03160044954802507020dbc1bb837d04360ccc17985bd0d521abc15d84f724e20aac18080dd022208f43988c1b050a0a640f3847d01ad0cce026801107020ddc3988c770b8249c4639858f0b6221bc14b81eb16dd0b6e26293c8850b314c5b49531189d08f60d0843e843706a400841a3807e0ff2082d323067208f202dd1571f890046008818b005e016c39985630e6215a444f95b880b74aa4008c18b005e013416d833303463d2c7b38011004a0e042b6836f0ac6156c1be85691e4e3f2c30385cd0d5e172c17f8eed1f8e0a1424082d904da306a008ce65004a0df41b786cd060210ac7938f850066086c008805b0fb249dc08288671e110cce0c582db066510862e682ff24f10cce0128e651e4e3d2c2f7833287bf0d0ca0e43278c2a4a3a16dc02f0316064c1bb837d066a56e4137c5630e6215a494295c884373d9c16d8fca80b70df41bb83371ece3d2c02d8fce83b732bc58b80b11add062e1ef802f009a00941c0873306de1cbc21e826f27ba076c35886ab04fe086c0c5889b087d062e012838106de09fc6248c1b031610a4193826925b23c72193d2d91f19086e0128e591ca6108410d8e7483b7013401785fd0e6a1ccc0ed426f804a1cd4399836f06fa0c04a93917503b7110ca2385e70c4e188c35881db064e09ba221c5e10c7d10f61ef802f0ac60ddc1be8569032606a40ce843d0076044c96d8335233a14b42218eed1f0a3c247a588811f9d10f602686ab087910fe012843f1e323cdc16e8ee6887f3bdc16d82df1dd110f62ad856d009a1f7c358848687bf00bc0128f2b1ed60dbc1be843d06023f8416d80251e5613dc60d826904ce0f7a21ec0250e660dbc397837d0b9a181c17f86ec87bf3a8c85f8fd8805f00bc02683df0b8649c215dc7330e5e181cae641a39cca10b47d2402f834e00ba041cecb084e3b1a02ccf4f1e86109c7a340538ada158c2ad8569052250ca017c4f701060134012802f00a610f402c905f1e560aec729405980b23ea47ec8e691f1217cc21481a2887b014c27b90bf0d4201647d48e691d463e2421f8fdc80b30bcc6104053804a014c85f86a100b2417c7298f1d1d1610fc799405984ce3a8c72288951d2d014e012818b0842014c7978fd9112a3e32029c421004a09a47958f1d085a17ac2fa402f81060134012802f00a6108402c8f2b04d23f62210c0251ca609a47364059809a020c01780530316009421680591e5e17bc01987bd2a3901660c5842d004a17ac13492a91e2e016435b81e11d7d062e8e78fac80a71014012818b0842417c730803310c61f6408280531e8e0834a1086070e011086017842103c21ada210c18b09ee0aec9548e4907020ddc152843d1cad0aee2168c208317062c01780250e6a1cc47958fd91cd217cc01992190fba22443fc82bb056a0f64144842108ce4bb4ae18fdc8843011427b83fd08423b4c085927288430a447a787ad1f8614d4938418b805e13dc2b6855b090e0a640c58fa91fb23a8c2358a3d0c221ada0c5c02f0532156c2b6848709ee062c2108e6d122e3912210c42d08410a66012851b05323cba28dc26904ce3a9a210c6b70c2228ea0c5c405004a417c7308e9b1fee1f6408280531e8e0834a10860703161c7c7db405380a63c82017c4f7004a1cd4399872f0c0642fc33e86a12a66146c017905f1d363ecc7a382930ff500be1c08377054e00bc0128e571e2e3d5c4438e8e805f009430a86190842394c7998e8b085a0a4c017889c884317bc13384211c8918666108c19085a0a4c738451b804a3cac7348ea31fba3d3c133861889ef00941c0836f04fa42fc7ff4421885a0cce01987bc83173eec6858f4681071cd43998083041a062a14cc26b1d1504265b78c77186e45646384083a5b20134084804d01060a64193c5690ac614a4012838106de0ddc35286ab054e09fc7a5832706660a4c61b8c3b080e30f2199c0251e6609a47f64327984a30842038c288533))) (q (ReplayFast.packedGroup 6 0x24161d688fb8ece1d22471c2c902de49d2221c76908850a4e1d5867b26f1030e0638fd6800b24d400280c284f70a4c83b829121b9030e13d8935041e082c06195390502454c1d583a9014e24ec4718c8f1371238e49d80a711c60ed447d8349247d238e47d8c211305030e13d893501862512108c72f2921030e329820f041619c446580c311f608444c18f77014e09f41d1893b03d224c448c42118ce2082c10780c312a60ed447d838d0366194c106820b0e5641ec0cc88a911660d043c982110f0624ec16982d910260a2c14790ad0d4242aa32ec3411ca909ee49a865d1832238c0148925041a083c105827b137e09f213dc20b041e030c4828caf0ca6029c13d8f77129a26e2657c029124a0834a9c89bf86ce412442289be991f2414610c8690f9622d439c4c19926a00160fd81f30009197649a820d0416232c0148c8f1882211432e8caf0682254c48a8c1912b23084a328880995f0e3410583dd103e52044a94c8f8416083c63bc0c311f531ce1ea838498e3042c13e40c38752030a555caab285d315e106820f054e0a9433f91448d131a244664c4986860afca4e4845841a083c4224c418756253261dc201055b1d9c33882ac986f04ec1a4851a986316843b14c298d460aa2422c3d51089309e1e7929e8fbb1b343ee4c25a7c21712610d4810f9d306649d893504230e8c1084b6f8d3a1aca108c21104160c0410b82fe962f04c49f34941868e250244fc5a1113d2b562d093f0955720748ad9157110129e61a18a13871e396c8be495b904656a2498c38f0692393c39c4917871e50bc9cb881e913f1db42e7489d9ff6226e8d484aa912b16442d84891a5260f723dac1b90f69221e0b0923a91070e344314881919a4d5c9ed48678b02563a431c59107ba48fc40e8821014e456c42581d90b660374250811890bb18741ee48458d2e0a9a3fdc59f0a6a17123eec13122c100a6106820f07a600a23dec58f0ea90b7e83c90a105be42423dac73107ae46123bec5851c991dee9c3922485270a541499062805303dc152401f83f6232a002c39f003e083c1058029000a54e232ec3b7077224c22ffc5770b9e12d433793b28ac316442ce859b1c59156e1b3833486f719741bd87630aaa15848d8836b0ca10dee1b383732362156432842e99cce1ed2159c70b09010a661a1949e84f30f3412782ab036e0ea41c282c90596156c05d80c9005503ae34b876481331b9c9a2404183f60a241ec825d04f255e404c83c91e6a093c1ce837b279608c41f0804106060bfc35280eb246e1df4105943924ca0acc17490a50532318c37e8c8e85d315942b585fe853349940dc82990df62daa159c0011cee3f8c7cb842b0c26220c91c82b2853319fc2b2856b1f56055c2998a2b1ffa287a13cc09907923cd4127839d230a3ab4174827922a608840218949046109e61e4839d07c201041748279060a093c756860105d61a8414c81eb04bd0bae155936705490ba604c90bd0792459c127839d1d5a461479a83e1268e09f43298605043e0ba47c792e301ba03c4772877b0f7a0bac2e090a50ee61f745098aab236a29e23eec7dd0b2251242d88355078a0ef44388f391b791f7650b87d9a816281a3dec21f0c0a0f2499d921b0c8e188476a477b857646bc90d42eb87920e74127827d043e02648b382e91f1e42f497180f10ef607fc0c98093230a3cd477280dd05d64d1c3028ead07c242944a48f230d5e4f0c90d86310a5e44743de87d90fba1fe650784a514191f761de94488fb329d42528a728f7b284c5558a79271a21da3bdc09907920e74127827d043e42f49a3860507c21dec8d786af08ae19cc1ff477b87920e749a383e10d42486a174c39d07924d1c1f086a1053349b4036921a8083093c04c839d0792010478195790709010604c83c91e6a093c1ce83e1008208c435283c9049e0a648a9839d01320ba41c280eb0efa010479a823107c21aa43bd477d80de01d4152477b849e0a648a9839d07920264174838501d6068491b82210082115c0a6840085330f2404c824f073a010479a82310d420f8204cc39d06fa1cbc3998025060202647ff86010dd60e741be802505fe0f241c0809904fa4f2c1f081430e0102661ce837d004a0bfc180873507021ccc1e4829901320aac152860724891c76155931f1dc90a661ce837d004a0bfc09883010e661cbc0f9814d0dd6180414c8c2d184e46345654701804a0e047ff827d0d4208c2086c2c328721ccc0128fff021a0c02069c0210032034a331cef903ad18de0a691608c670b0c1a683028c331cac40b445388a61f0230ac2570cc518468ae92108beb17ec40645f3861a1d822f0c70b0e0a179a2dec58f0f1a4eea2adc24f0ab515b6127883b0ab70a948c194b104f9146e1c6895b2449138e0ab848ba2b6453a240c5a50eb911ae3e1915f0f0645b48be4453a2b64842221c5a10aee1d841868762887f55fc90844218daa0d24ac842778276138a139c27304ee0e12199c08f011600aa186c6292362191c90142f380de107215dc6470c56179a142c04f23b908f6091830d0ffa1eec0b44205844a417a0f3c8bb11821f0c3ea81d903171e0c229886882cb43c489f831121b104262cf916881d316448dc40838e324c743894059883e1774232405380a204740b2809a809b0134839848d22110136245848f20cd) (q (ReplayFast.packedGroup 6 0xd3445544bb868e5362257c81711764e52221c5991251004e009854707c60f943dc88850ed2128425784bb11d223b42cd884111ae0f5461884430cfe0eb41d58499118a234c88b883c92d30f8c1f2859b238607623dcc7b90fe307f447b47b980261dc40fe80130f72167439681b507ce0f944748749075a0e9c1f488c511b623bc98a941e8f73004c2ce872d036a174e1f383e503fa4e64469847f0ba34c54436447f83ea07f4462428d836a0f9c1f285530fae075a126c38f285d074e387852e80273b942a38ee71da6004c0fa890b13960edc1c7872b036a0f9c1f2859b0aa61f5c41187cb03ae50bc3c1815711de0d040988015812206ba009c47f12d2166c00981f51211004e7738ed300261b3436a89cd0c6e263a009c3b7071e1cac0da85d3002a004c00680070ba24a0c7968891115222cc45a83470692456c3c9813d10d21ec43d987b90fe205a440c81d304c20a3412649699dce1cac0da83e707ca154c423882311663fec39c86cd07d225a431b81fd11b525a64e3899310aa07d40a68969121a0e8ca1f8633133d3b9e0ff81fd11c93b4e1f388618da648ac117485b87ce0f8c0b0850d10c21f5c71f447f87ce216c37e83bd02c211fa42dc85b03fa237a42dc597036a0f9c1f18ed30e5a1be42858ea110b53b4e2cb81b507ce0f8c1f28ee50e56205c423881f10b622cc286850b02ae07fc37a87391da627044c583d127bd3b960fe88f49dc7244c76cc1f111ed3b4e1c783b72b2921062cd80e707c60f94250849b10821f5c9084ecd8f9e4842765c5a7271500be317802e9d8f4a449594ec38dc2179a75fce6103c53a9e54d84a515453a8e9b486e71d9905fe0bf8ab48d13456c8ab8688993b0b0c64e4ea187ca0f9c40b4781840e09843c04e9baa96471223dc47b2a0524fe99e929c886f03141d685850cde4abc7b68487127e159c9ff84370a653a5e2c7859118193a3e34288d49d17436418b90a29d070afc9e64e7f87aa465a73bc6cb24b2155c2b384871fe5396e30086490bcd00160028e5a821b001408645f3800a17ca492c005124924ee002893a85d300141744333800a0cca15dc0050575178600285e0861b00141864443800a110a73ac0052871030600280c0808f00140234e71800a53d2735c005288d39a600295769ccf001496246c7800a1b1a657c005195d06160028184850f00141434e65800a39aa730c0051dc931de0028e6698af00149e24959800a4f0a4a4c005129106060028180829700140a54945800a503a4a0c005283524de002940c926b00149db4915800a4a8a465c005241d211600292028bcf00142f3402b800a00aa139c273044d083e02e92d2841b012c0f3420b8b02516a014c58d094e3c0200fc793038d0016002801f1cc200a2002c005003e2512002c8cb122a0834105820f12b2001415889371556315c1e68940841f00141588845126d082e107820b07160e3463b89349cc309740024029926a251415888cb005224da2b2c3750aca1d8a2a0c573097215042e24c7d87464c72618c3d518612b5e91e8ffa92734a743e4943e9143133c29a852c8fb716043a546478d76191c35e432f843e3e3a194c32f06520e123d7c11d00ae1de23aac057012e1eba3a7c2c927c9026e3ed809a8adb06dc2d284cf090511e636a88a10e7109e61d6954884eb17ec2fc874283df0ffc200847908e6139c2b841e785ea4d4a0c3c11d062605a20bfcac727762b02086c1bb276e55e2042c1e9079a061c12782a5046a15b472f80852af20e141c382791076043472d817f03ce2dec5578b690daa0d2444883b91cf22df20f3c3cd030e093c15282350ada397c0429579070a0e1c13c883b021a19fc72d83b71ec207bc13a8c53127224f4567859d0eaa3eac7d388c10f8222a40e287d5045e0474466805703cd09d61db86d5069250bc448881d28522b820f7cc51192a4d7c0b5417f879a061c12782a5046a15b472f80852af20e141cf82791076043472d8b6d18da311c569942b1cf231ba042c3cd1076093c73c8187054a08d42b68e5f276e06ec1c2839f018e09e433f808515a62b5c5708ad9077216643aa88c110963cfc0fe8adc810b093c1e681871cb620ec33f82a5046a397c13c80a7018e15b49db81bb070a0e1c1cf8e791cc209d443494810f8222ec43881ef02fe021463e41ef8e9e1664a14858f16e607bc640474f990a166c2c68b7d03de324a042c17f190a3cfc042417f879a50a43a787550dea0ee419c817f16d939866368adf192a320c0e383b92375397e1e6873310761cd412782a5248a19b47ca456d879a0da416482cb276e15b272dc3cd049e0a9411a872f0756396c9db81bb2869396e1d5872f079a093cabc91e90ad904361d1810c9cb30d2442e4e4d8b4a393272bc48f144d1ed63da921684e7009413945ff8ee217fa04cc5390131221e1de88869cab163c9c14e5382763b62727c1b9207939360be947c81e700940794e49804a4cea3fdc5730ff50dee3b3837a821314d40844e45873e4f62075c3d501d501fe1d3807e929b0dcc4a64d0b8cce397a657d48b0381323e1c9942298430e949b642458e62091260cc149243d26fea818ea093730dc4aa24983804a3a0a4a9c3ab290925361c08ef0927716948fb86150bc124962d285e10ec117ce2d283a1079617ca48cc2cb0d9517ce3b585f32409) (ReplayFast.packedGroup 6 0x13cc7e948c783d607ec463491191ea163c0fb83e707ca1cb40d99326921f1b34ac9490d8afa232c3a145af894e16ba211c42323f201bc0c8490b93a6241c4c94909a30e0fa4954490783ee0f9c420490187421dac3a348f580262542479c59307ce0f8c1f291b310b214340ab81910a16037437a8e81093d23c61c681610b2e198a477c0b1076e48fa46fc4d51db9236e32491b08fbb0afc1a2948c86f71a3c1bd41e39cf6133c2d481910fba14b204fc09f005506062d3818103c5235e1298251226d226e30086f0861b1d64186435f83223b2c03780a31cc2040217bc58d125107de1af81f711ae0bdcacb889a85ef0bdc1af889b83e6237a17bc8d703ee0d7c17b81e503e2226c47888f511de054447988c70b1e236c1c4942f26662074410915b109623342da848f11d923ce47781510692236a44dc58f07ce16c444d88a291af23cc1af415182a24da485f8e6e83ef0d7c17b801311ae07dc4ef89d913c2004c2c285f3136a1694156876727de25ac158897e90671a4c15947dd8a6614dc0f041f790660d7c46b81f713c61f744dd832d06b216344e7432d86820d1c1a489a5248e26520fbc83306be161419685f303ee23da196c35f065a237e0f888e482a3161426786e702a214dc280432d90660d7c4808ed911be0d642c8858d065a24a246fc35f06820d1c0f8924711bd2406419890106b216344e883590b1a1644494835f065b1d9c1964901868e0d244c3899711431d9c909483385ee0d7c46b89dd13b620cc4d98901069222844c9490186b216443b3832d125922861d683e706820d1c4cf82c303ca01fc0a28303125a274c3668591114123a61a38349133e01fc4c9483386be0bdc41948d791e6235c0f288e891ff16344d648f98e1e03aa479c01303e223ca474c1f1118d23161f383e5036a1644993483383ee23c21afc8c50026243c474858f06be20ca474c2f7121a004c48783e707c60f9448985a511d223e40da859111fe241c1e5890112221dac3b0932712073e7428b8fd29203004c48788e911ae23e247fc013121e244c47488f905ee24342d288d712221d9c9f788ff1212004c48788e781ce531a46bc59111cd217e1c795a88b130f5c90a44f18b1a126a17bc2f70b1213c4483458985ee004c487858b0b12216c481835f12260f441db83e707c653dc2d8835902ae21bc1a08859297e1bd442f435f8e5a0d7a2c4c2f711f2235c2c448e983d2231246bc2f70026243c1eb858b07ce0f8c1ac85b1068221bc42c94bf0a1a1bd40ab83131206217e9b883491201162617b85030b1120ce0f488f889e307ec46242f7802607c447984f103e2162c42f83e511d2235c17b88330ef90bde1f38131028e0bdc47748d7894a23b2278c1f109e2217e42f81e5118d217e42f88f5036a162c46b48e7836a235e1f283e70e564c9a42fc01311e513c60f983ad10be13c447d89c091a71ee44eb48a19e3e16c242fc85f075a23ec77147b98b160f9c2d887b911370d6443887212a090d7e1f383e5036a4c9a1acc3e707ca16c41af886f06b60d64424484f91361ce21afc3e707ca21741af8361264d211e7b2846e889b113422791049067029c7b7846e8f730f9c1f194bf235a12aa278c4f106be1ee2009c0131dcd13c639683e707c60f942ca86f909e11f760fb88f48ba7458c24c45d1a7b6123c46645a388be179a2c4c91310be24322a9d15f0f861e0c3ee928288ff1dc4426401383da004a221d55b0839004e4e3801308fd09de2cf88a0802709dc00983b703fa23bc2a184b5113e23dc3dc88f10b3e133c3fd87a70ee2207445488f502d64a0c46d86cd0c6d09de00984db03fa3a842ba83e70ee21d2433783a70e8609dc46d40138026263a146c3f5005501e620d841d0bae00641ff401383da01e42d0876d27de004c0fe828c85bb1db420d93651da50a36473891b118e23b446b84a312d101e64e5801300f215cc1468443138a1dc416e85530b8a24cc2c481b513a2128c7d185d285bb0b74221c0790ae6272c221828d0ee217142c4847f0e5a06cc2e94553851a01e42b989cb0b45110e0f6872d051a4e6425f8443118e234c2a981bf08fd154e0da83e707ca174446242dd897e23da146c1ed03fa23d447b847f07721cac1f383e50366231c2ce89cd051a211c40b85530682055c46088b30f9e1f2c9ed864f250623348a886f506260a5446f82dd11ae4d3c46d44438b3a110a3f8c62f061107e61fe83fb00324d2a03cc1ed0fe2213c4958079121607e447740798b3a06d400989c30e5a0f9c1f183e5071a212440b88ef0f8220cc45487cf097e54ec43688cd014e259c06e939913aa046403c90090861213e3f881fd03ea231c39683e707ca06d42ce8849102e207442788bb09be193c39092251189272e4e587f11dca4e642d085c127de07f446b82b111a5246e1da83b712353b962a181fd1d413b4e34992289d4323bc76988f49397272c29e81ed10be24b2618c3fd07f60064aaa49cb83ea16740da872d07ce0f944248ea1103a213c45d864f07ce217c29e89cb121a137c3909224939b06d41f383e527da09324e5c5430a7a217c4e949c783fa231a4b4c0e712d1263e0fe88e8802707f400945a38b461dc42e24013802607b446348ab83121c3ca5142778d9a09da42fc3b90f71210636b82768f730f9c1f185950df2217c9ca47698586)))) (q (q (ReplayFast.packedGroup 6 0x33a333c6790cce179a769ced10b5606847558f631da5275e4eb802a9dc705ac5244ed98b563b4e3bb8ebf8dde3a8691e913c9d3329fc531816b15293a063888709249d39f65188a1b1442289c5118685094e551a724c7c92a99389e78894c509aa14ca64ec2c30e223a7a594c4031fe617f43018e9893c70ea406589be93c300948a349df87a63afa4eec72f0b4e133ca518ecb0dba15c4317871511964a4423195d493b701642b849d9a82e342a4ebd25524c1275695481e1232d1b2e26a86ca93a74a746ca49d1828a1df405d9343019200ac0db872f217a270c8ab93db0cfe456c2c785ab0ce2220411c91af113225fe29f929b12fd273e0be94a087bf0e241ef49cd90f6208cac049b382f626ca4e5c1cd132b02ec4ca4279875206dc12783cd125619c462082790c121bc24e3c671230527161c48e5884230b2410845dd88ca178c2ee8714938719c413c49c1a81636724ddc24f04f926d629f8fae8db71b6c5f94955849e16941ea869701d61c143858954936705c401549af894a26b69c08fc4934f0d0c50f43c7878e52a24d2cc770361267e1ae948c933b08d48c3499b9c920aa24cbd17f18820eac3379183008603349a94995819200aa4c9c16913234a2c00b46658cee19942f3498fa70e50fa4c5cdef0df636624c3c38f0fa250ba4bfc4c10d6d25ee96e86c9267d25ae1c981c692d3034c92b4967a422376a4b2c9311ae125564ac942c925f1dbc9f747858b2224ba2eac7850ba9254634b83d5049e4c149a34947a35221524a1c7c322a924f65948b5e926745dc3e69210925f16345ff492d8b324cca495c73323d124a611085e68f032d7c7e28b50800f001c3c047af800e1eba3aac0070ea9062e003818a8f13001c3c44017800e005a3bcc0070ef1175600385d490ff001c43f4785800e1e123bfc0070efd249e985802a8e3b1b6ca4a40cd87a606e433983a3049e25749a38ead1f2a03344a48f350e39248612783d303721cc42d480eb0d2e3f341c291970d924b7438c40cf819e3f5a48fc67f2665020e75680829237500443849138b36389a04ec09d070924468ab8fea9217161474249078b1e129422d921101ce1a149bb4903903e50fa10bc217060123fe342933291ef1e3498448f5894a1a14aa348f3a80a21b21f1c8710f86457c1f148ed81ba4ff2472d3fb2421234e1a3885c918f46ac79f45c78d9a4c4a18ac3c50e5a06d48ad9157062a204a211c38f258e1f24ad443e7849e0f3485e90491d5a3e5411b895886b70e841ad4137a6d604dc46643e58f8222a41f1cf9920f50d6e3b9835127b101061a8804086b30f1491f85c72a750cb61b98fa6826f001c36a805722ee3cb4459811d026e1e4c0b4886925861eea0fbc7671d7500363178422800f0f8c1ac8007001a07dc47a81b307ce0f9446993270b621cac1b0835b10de26ec4e7885d11e60cb44ed43e391ca231c1ac88f511da16341f148ed86b2001c3b393bd1d9e25ec158896491d3029c91f48e5801a23d447f835907c7001c0fb88f503660f9c1f183e5264e1d9c06d831d1f3a18a44818422918f001c00688c703d22392463c6cd03ee23d41f388d30b6221c442884df07ca06cc993835b10f6208c1b08359000e0f8ca1f945d118e1d9c06d831d1f3a484c314842291a723d42c6800703d223b2463c99d0dce261a462d2092b510d66488800703d223da17bc7c110de22a443490090b65001e0fb800711ea06cc1f383e506b224b4462892f0e560bdc993435983ee001c0068927071a244449988f503660f9c1f183e50b1612ac993835910de21ec1b0834110b2208c28694bf02ae1bd4189892107a24dc4a2e891e918b001c48889330ece001c47a88c505ee16c2462c007001a249c4888933242624840fb8013a8b221ea006c8c7000f23d446280070e562552003c013000e14e4003801303ee23d4462835b0b2216c443887c3038a04c448888d310f6208c1b084cf0afa3f4c28086e7132e517400648d3800e004c47a88c50ece14e47e947438b4a0d9c1b68763282e2492371c5a5099e15f4397874323621b8c1b3836d124a50543b1400d8ee62702003c8f5000e0d6c462400783ee23d42c885b110e21f0c0e28131000e00343b388f503ee16c443d882310e2214448883e71382275c48384df132e1b341d38633287e269a006c9110ed6246a003c0130a0623d42c881f707c623142d88fd312060d841ad8871202253dc3e181c5001a001c0d581a91ef639f43cfc1870f3e209a42dc3ab03820feca8186070e891ee630383fa802723d42c881f707ce23a446285b106b621c443d87c310a2208c0e281310026234c3dc890b1366274c1ac95a909be0d044cf86cd19391ee60fb88f5118a0d6c2c885b110e21f0c0e2813106c253dc0ab887b10462144437885907ce0f8c42d94bf0dea1ee44d7899d06b251741e8834126e226423dcc8f507ce1ee448384df1336262c36683a70c65234e47a89111382234c4ee401391ea164447488c500260d84a7b81570b6221bc42c891107ce0f8c3b589dd10b652fc37a89128027004c1f18f9d2aca3f4a489c91113ae269c483834b132d23a647a8591122624a44d988e906b124a647a859110b6250c48988f5118a0d841ad84ab10f6208c03f893d28ba251a00ac5450029244e47a8911118a244c48dc1fb11ed244e2be876b1202) (q (ReplayFast.packedGroup 6 0x3cfc43d8823287e565c52f88ab14d91b1601885ab04024b3c01889f714ce22341628537099e06e42d386c515461cbc1d5857d0ae20c8c943862f0dea236c3b38aa51c922742362c3890daa29e4448928714ea0ee43878aa4858b00c444989e70d8a0b14438887b0f86208ca0f8efa858b00c4162899e8d8b00c44cf858d1126279c36282c510e221ec3e18823283e3aac0b58aa924260e241a489970ece295447f8aa88d8b16343629222912700c44f6838d14d2267c2c688f70b6229ac437887110f60eac8ab87c3104654eca1f80a71e86297a3d4c7a91126196a4cfc9f7153e299ca0f87c3103e4b3c4cf9580995f133c2c480dd09e21014191493b9cca24ea547c347247d1e663cc92e8949f05dc338899713ba1d2a46dc8db1089254e2be876712a5223601885ab111a29fc53089f11506129c2c685b310e21f0c8af941f150a1ce45438f2f0401223644688f9149e3c7479e83b71389293e44688f90062169c54783df195e129c74c8a711ff2560434b83b5149d32be4e88a752b022a941da8ff90d2e294a547cf1711f2128440f88210f86457c425953b22a2507c0538131195e12942538a8b151e19cc8f381770a723b2ca51955308be011a657ca8d153e1ce425481770a72528c2708aa3152e32bc5524f3d9416129c5074f1793e6129c4fb48f994c6129c533488d806216ac446803111f20e3479e8f4f1e3a16cc1a4937310e221ec42e8a170f86208c1d9941f1e2e39345084f4f9e7a00c447c8f4f1e5e00c42da887110f61f0c411941f1d5622840b58aa89e9f3d1c2c685b310e221ec3628823099e0f7c7218f4b8a721fc2721c5892522390c53e4f4795461e648bb4f3d806223e453385b510de21c443d91570f86208ca9d943f014e297c79e83ab1e8722845368fc5138e292279eca6b0d8a565c7268a6c91f327b44f289f707120d242d3858d10ba4dcc1d983b513fa27bc47c89ea9e73169447c4f3797b22ebca0f8ab89e67507c6ae4f2f837219c42be83ab1d761d2c3b3853902ee265c4ee4f219bd2359ca0f8b3e932f0eac1e989971882271c790921496c7363c71b941f16c53cae3d182809e4f370c598941f1ab11fc60bb85a7250e1fc429541e18a2e07823dfc7bf0fd6083a790c04324b93c265308a8513e2519c54349878f9e456c40e89869397272c5544ad7876a5602362c7c322be1b1456b89fb154e507c5354efb950a29a47898a10951f27cc547941f14c53b964f8941f14c13aae54289f9287e29da4ebc5ab006208024e5c9fd14da519c55641cb86ce4cd20a7c9e5140a2844a338a148177275c05e802a80630ea401885a50396133c2bf814f1d5614e40a38e4d1dca073405d89b3254e14ac0178417035e272c1a941cb8062079477d87691e3a0ab42d888711e12457c0e54efb806207941d482ad12aa3c7477d85b110de21c443d915b22be208c0e58f19068e0934551921114b53c762c8858d141d3c665269211150531ce398824f18e53c5e5378a5f140e3c4e1db95809e1321c443d915f10461b141db8ad72b0229aa781d4d91429269e4d38a1c9df729d45378a4b11ce281a77cc59129a53b9e29781e19cf607840c84ee38c9a522275fcba3045e2ea2747d0f9035644f24e1c59117e125fe2c688f6915b22b433c4847a4fe35943698d5e82a30f5c330866d0bc224943508e7a819f1a3c3284031946200c40678151029e211c4e183b909c24e8443d882313a21a147719353188109e654f915914a9033e423803109c221ec41180cf12fe390c13c8ee309c221ec411886f22ae3f144e8c16b14cd25fe37d88a2819f079442383b92742228c270886f006216144e5817b0b56051433f86f51386033c1d486fb13a20b0c1a682ff06764834033823b12fe06ba4e8c8470062033c5038a7513a245645254e4382d6297a423c0311c86033c540858f028e2a0c3be8f3f094a116c05388469c87390c0678031281629bc13c8ed29c87033c018872f036e502c53790bd1da531761dc886f1eaa21ea4f1ca5b22b22a8a4cac4a51d1d1e7e54c84a5153d1b165428a8727762982064c58d154900c606780c91dce03242d58777019e140c0f295631c8616c4437887122b6455c8af81cb1db2193c9b5805713c648f4377913d034206a40d5908d208243e4018879e819303241d48ebf0afe053c29b81471e8a181c0e680bb1366317493c86c51f5e4f944ca4c5d829e0ea42bf8147039a02ec4d98f450a6e4d0c4e586e10666105c7d7807718ba06ba77bc6d514f13afe0f295630a7e16ac3bb85b110de21c48ad915722be072c76c864f26d61bd40ab8faf1de23afc4e5c3a9028a4d0c4e54ef18aae4d3276cca89155a08bc55440c9875203240378ed90afe07940a394ae9db3037476c4eed8ca2179a064c0dd019e032476c8ee7829e3b969d38f449db30794721d5630b6221bc438915b22be072ca6388cd1511072e5088a09045e2852064c3a90a7e032476c857f028e053c7a281cd24f202ec4d9852e819314fc06e80cf07523b9405d80c903964d0c4d983330a5e07940d7834d1dce3d14a2686231c86128451094d513fd3b9e0648ee71dd31c542ed84029dcf175c2014ee59cde05140e685570aaa14ac294817d032a4b247f983049da7163c5408a83135e2932768c3c5114628224bbc37912ed19e6161833e819f3b4c8bf8ed12466) (ReplayFast.packedGroup 6 0x77e5358a5b15462a9c50a89fb08a6507a067c37b0bc2179c349848080630e541c98b3c801716ac01882c503be254c4eb800b1502033c16281df109a2a1c01889f107360e8c54182ed0b1a3cfc544886f10e2455c3e1915f1f8a21a439d919114990bb62d381df019e4fbc17641df819e002c01889f1150a077c0e085e88d8b4ba436988af1166214c42588aa83bf00c42d5820100162a04542803113e2033c16281b9150612943cc8a870ce247f476786c50dbe2a24769894903bd05460738ef8819f033c00582c5074616ac0a880cd141225549fc8a890eee16c4a05858110de29bc7f7942882a3002c2d59271019e00c416283a302a22a243bb940b138e19c453781a52179054612783a312aa054473c47bf8b4e05dc4ef415182a23c6a067c2c50f7e54fc2d58777058a1efc01885ab019e08023dfc00b0f7e29345448a8307864b923dfc00b00621d9c4f88a850bd32a1c541839b12fd02662be8098886b00fc22b41e18b4a4fba0efc24f07464d1c13f8f1b0d6a034c10f899a83372a2c2528a8c82cb27dc4f5921113c902ee1d983b51495017652a9211153d002e01885ab0402002c162824f074605dc9a185a713be087ca3d81648017002c29f805d1cf9002e0b2867300ba16ac01882c512a608040bb85a712fa002c2f481c103c202ec295856909aa10d41f5819a81774d0c1d1862f1ce6105c05d81df288a17b492a954083c31bd41d18011114607844fe8aa9155a2034964918d04420d34723813129cd17a600586f500ba16ac01882c502ca25f410092710eee45fc36f86e5033655d445189fd154a29f420cc38d079f1634469419b879e3272005c16500ba16ac01882c512a608040bb81cf0a0614bc0cd92a90832436489f90a3062e1efc005441988321dda0cdc1771de24ffc33984b11f5e121c0cd80ba883345fc37286730bd2106405d9445080102ee9a183a3242a02ec1b9916e8bd3107c236c019080110d637a92c903c3228c89e8aa90da62ab202ec5ab00620b140b28953040205dc2d383a30b121da416881510d8a086402e853f035606840f08e2706f20b1c21a86f50bc2088418286cd13ce28bc50f834727ad10d61d18e7b0d2624a413f405d843210d402e83eb0bc10866129865e80bb10d40a8817707460b3c12e846d01b64364851868f00ba17842f4822124d643247489037043200cc9be446d886a1c2c18486c502a20e8c236822124d63a4411085ab132e12842da887113ce520451749978bfa288c95c902a886b05440bb8ee71de24ffc7d784b1090e066e05e810082cb16ac018820102ee0b149a185a702ca133c29c92a70a5618bc0cd83d313be485400d80191cd20c220cdc5ab006208040bb85a702ca14e4267852b254e0b140a683a305da54fc3bb8e73086a066c1a68c26886b05dc2d392a70a72133c295862f0fe24a4490a944d06e2474c18342ed806216ac10080cf058905962d58031040205dc16293430b4e25f41d18165049e25741e989df132e485475681491e3625243758151232e3cc431991af24b606ac297416582ca14fc16281ab2a55059601885ab04020b140b284a105da10d437a959f146208043988151137d10d60bb84350a5d26fe4be8201074616241eb87050e16511478d926306f2088474f42eda29a05962d58031040205dc16282ed137e27640b286f5114628c20b2cef10a5e3aec73989dd0676448475381652b2e29f24eec341069a55d48908ea7071e44fc42e8e8b0b1e29f24ecc5ab006208044ec82c485db16ac018820102ee25f41629271137e27743bb8671149e32bc1768d069a172a742528aa485db05dc37282ed011e100a176c6df074606bc59482ed0e2a24dc1e78f5a9a0f05dc2d38f312a9e155c2958e73082a309c7744caf8746067c0d3834d16521c54a2682c71fe60c1a594c62f0c46115a527c67107463bc49ff852f2a9e105449b82531c8e1944aba867f0506029c9d089fd151e29f24eec20113b30e8c2c49445165126fe16283fb0c0e26fa236c75908d9267e267852900e64a924a9c57b099e254c100419b8c5e0e8c38a944d0bc60b1c183869d043e066c21a86ba819f14e4267928702ee3b2c3179343074616240a88705288a01bc935925506be088406785e692a706e42d389d9099e053429c8177250e4c4c0238eca91ff0ee41d98bd08a97152c2d8432f865e09f2455d3390b61224e1d983b51a0d2236312852e8d8b169c1eb87670ec2036c8fe868f0bc114de2c08e6688db342c2f042c5806222341628a6113e22a0c1c986c5150a133c29b889310de21c48ad91b30f8620dc8af957d038e04c405383e91502116c2529177150e0eac2be850108da194c4558a0923063c62455c57d075614dc0dc8177195e271c4ee48938b1a3cfc1f48a808d8b1634191d405283d0b1601885ab04022234162853700620c8c47f857d075606e4527432392a6224c36282c5099e22344cf886f10f646cc41183df1c8603741f48323080a27444558a9a93a3163422d84a50935267e2c68f3f11560fa454d48ab871214dc1f483490daa29e44488a73077222ac54e495391261b1444682c50a6e00c44a9887b10460f7c0b589ef115627f24a9c58d07d23cfc4fa4893806216ac100803113da1b14162888d112629ac47f8a6d07d2299447a8997149123fe4a982c49127163429b83e914ca))) (q (ReplayFast.packedGroup 6 0x1f0c80241858e620e8c723825107a20b0c0dc8f5b0442087c63b81851cf622b40c84ff981ce376a7fbc2551f553fbe5ca82b117553fb6abc90bc9c9f0e8c12791991c9d3fae3668ffa9fd30de41b583029fc7457c1c7873b10ba194c1a0955f15a13f8651c886d13e13f764bd82a69faf21544fd4ca1994221b45834fd58c2e45245cc4fd3894a2c123c0d1490f0138ae2c5858d1c553f3e37c957a938716344e14fcb87720edc5fd4f479e8e56a209bd1771152456c09b46e38c061b8a7e1caef287e32e27ddc38b071228d27dbc6a11ccd3ed649b83069f6721c47a94fafaaba2a1a7d6d15722b64dac44081571f693eae1e6924a9f5327940588a0089672a8c25989f69f4b3a642d84f9f81e203d40154f9d87be2ada7cbc76703c13e567a98f91957e300c3068b8a8cab0ee43d041838caa2cfa093c72f079a093c1d589c7000a02fc05b80f50056049c0c14f8f800a042c4e342f787360bda497c5a5125d36069088d809f1b456454b4f898b1a3e161cc88f69efb2ab442a8a46918f16344634f7b8b1a163c6024f79a55254da74ec66d1d393dd61408803822a1af215bc121056e200c3fa4f6f8c5a3c5260dcc1b10aa31427b5c6e902a64d027b3c11120c11cfe39f85289ecb2d5c9088ac89003200400b4f6393ee21b451f4f5fa38e27aa751c9fd0162291a4f0c38b071e336a478c3bd11e118161d38ea28adb1cc42b642738c0a09ca4bbc5671ebd033e3b380ce85f30be44f0444d874625da04dc43b089900ce019809a80630e2401848ff876e23fa4e3c3ab138d3d860058a2a91230e344484663876e198a7afc55929c922662c788989ceb0e8c73a4f57875619c43a54f55876a0edc5cf4f4f876a0ee41db8baa9e930ed41dc8a5c9e8f1f2494e4f4381ce512276ec76706f63b7279ec38f10b93b761d38657126e155c3a28669128a178476e4f31871e0e345a64f2f871a21726dfcf2f1b9a129c6df4f2f895212946e04efb90da331232bc3a7126e1d1a32ac86d199d1756434907b015e02ac32a86570ba93bc66eb91591b993ba62c68ba09dcf367442a8cb68f671ecc00b4e998b1a16445eb415187820542148d06d05224342743c6fb081d39261d987a09c8b0d042de4c5b95fa0f7c57d4969aad22cf23c5c3a70dca1d12380d283015e048409e86cf0f161332333c22f0cb346a47a945e98b1e481a259c60d147d0f8654b8659147d0b3654084a5150508a62319556829f53f401892808047550c0e3400b80160e7c0a7822903d601040f983c7059a199c01142cd8792093c4b492e30032034c2f442298016053c114839f049e19cc13f804105f508a6005814f00820f24127839f034a08a41a7817d125625544ac82fb04fd08a6005814f034a07ac02083c9049e0e7c1f091eb295a1c041c282cd0bb6177c12782291d890f86005814f034a01041e4824f073e49b43508c5b234609fc02194ab25c509e64158a10834b00040d2957883bf16f44f5416593d645644fb414f801607ac1cf814f06a24294755414f9c8a002c0a781f303d63a4c1f085a5096639243368165094217f435e41659e3a16cc437887122b6457c0b281df04f248447a38a669c8b002c0a78e9303d61dbc1f0c3e114ba285c55294cc87c33c741f04aa594ba285c0738aa4928721c42ded15f12850f862d8887122be077c13c915915461ce4533427994b61ce452441df940a1ce450a414f8b7a053c13c800b073e0f1c1a883e10ce2070474285550aae0ec474c81eb2ac616ac2d8886f22b6077c3ec93a10f4e19fc29f8f488b7b002c1cf8279029e0d441f0837103e63a640f59563078e16f42d8886f10e2456c0b2940b0c3629ea0a7ce9900160e7c13c83c7029e3a1476794411c8a0dcca3b4e4587c206ac0ca8ef0829f3a6400581eb03e6053a2dec9fd155a2aa41cd88f684f3002c0f9877303d63a1a0efce4514b9053e4e5814f078a077c13c85bd274229243428a669da71fdc8984e99801616943b784b3242639240f581f31d313aae50d8a27146245644ff4e999452279c7438a1f0fba47f450e4e8b953e29d44fb87dd14cd3a1e5178a2913fe279c73ec39b0b2223da734c03f080539165529211142d250e9c7894290572814a0f89e48d4f474c353827e8ccf199c03794ad04be17a2333ce45032a06ac1cf83c700820f24127852f04de47ac73440239c8a0f24127839f24da20ac31691f30cce01041e381ab25c646bc29780231cd3529c8eb838492d352b44b480410bd139263478d069c871a3c2f3423f847e4e9431386b492a7254c2974e279f2a0e7c74383e09a0f0f2c4924cafa31e18a49584c9da3621d142be9406991726cc0d7422984521a8413f4955846e255262dc3c9049e0e7c1c286a11f29069632981a483a705f40e94c27a98a0d2a346c7310d19293e1de8ef893bb322ca058c5a93b31054311852e93af16947fc49bf89aa05724cdc5db2329265e14186b704a656fa4aac7110675254e26a871492530194034938a92330de4129833911a71c242f348ab89aa22aa39fc73f0a5522be20b80768e9f4aa48a0833a8307060c3a748ab8e122462429c73918150606013801d290e0602333c7330cce3e523ccd37b0a5117a6127839f2722468a240c24f246e024c01e90ee824f06ec09343958d76191c34e42ed8506181413e42c593e229bc54287dd14c1) (q (ReplayFast.packedGroup 6 0xa2c0b34247900e091c3ff4167859e51bc18a81e907122f345d38167103a46123c4c2cf28de07a41c48bcd174e30240b388050cc90c563b391a8848f091c624428b8ece3ad41c483ab0ce2073c0da828b247e4614053881d103e0a0414187c3100e084c123941f0f121cb418a890322aa34323c4cdbb1c6a0b842be86cd1ead0a2e0da838916562c245b082bf0df616749df9267117a0a2c3c44209845a46d410481e90fde2de2475cc772222182499647ef9d7615542be85570ce20eac1c488eb19260d240b5891f103a1fbc0d587a6923f0b3c5508d4122ba452a475cebb0afa0b3c767811b0ce2403a104c22d236a08243f1c1e916f108260d9830b07120eac33881cf076e1f8c396859d069248fc8c2851b0cc6029c05580af103a04cc141915b048e2334409805704121dfc3dd8aa102d11fbe1db81cf247e4614053881d065a0a0a3f1c1cf0ece0e246a383491fa246123c5c1f10ece2d848ac8b528ea30dc4175c379058e0baa116d1450f1608b43f18cbb196207c43a89175068e1fbc676859d123e0c623f7cf970ece33a4426888719cd1f8e3c59145045a1f8c3f788eb0caa07a477e48ef9fea4efa475c8eb068e3924475cdbb277a2f32407cd8d277a2eea1acc3591aa91fbe3f18c5f068e23ba3f1d1630fde1f8c1c581f11e5251ca3f1c7e3074e07c45b08f970ece1a5c0d891bf16b62d4c311863108b61aec15484a1097a03745a288eb23711f8e0f88b1888e31f8ca0391be845b0b3ca37822d197607c457a847119da45d4150c38927520c641508aaa88e34ef47cb8b91063633a2116c2cf28de46d432a91b5059e51bc47791a901620b3ca3793bd179a300415f845b10da1d9c9f7855503621bd41ea86970f821f1c407883929a208b4153836b237e46c431186530d76128423851bf86f606c49f78555108946e65b093bd158945163c591b52372451461551bba94247149e386f5046e1d5c33f82ab2822095c09f89370c6545160f4914516f146e613a8c92a36b07c456e478b8f1630fa3f7c1f116551e2e3f782b119da1e2c8ac8ce0a35b07a45dd51a983d230528b1c1f11f5b07a4562423d8e5a06d48ab88130c9e1bdc11e47ef8ece1fbc8b18d0d194646a467f884d106634ec6a088871f5946a60f88b091a1a3eb4058886d0f82456c71f8d41019e3dbc69d51638fde0ac465d81f115ea458c8bac1e91721458e3b39163196221344198ce7110e33a28b1c31b19d2033c673941f0f82456ca1e40cf86f61d9c0674fdb8ece0e9c1bd91b10e8a155449b86e3a2c61d72067c6e3019e24942f086dd2a111fbe1bd87672426195c7ad88cb03e23f6c1588d4119fe34ec3f78b089fb72bd46588ce922de339a465c37b0ece2434465866922ea2512419c76710653b762f089b4906720cc76e4fad83d22e9a3c5c1e905622e4232bc37b0ece195c379870d0f1524464888fac92070e34103820913421ffc481432d86f20cb22aec3ab049e09fc8c183d50e623cd411082310d361a647ed855d1ccd468e1c9944a83930e4c0e486d727a146866f5911183924e6c7294f75810e00aa7b7c66523420722624c3ab1ee9199609d866492970f448f293711ede1d9202ac42f00aa24ae3bf894a827f04fc0a4802a8ccb1b5c62440b382ae4442002c24f07aa0eac002810b01ea02cc8c182ed1256199473282371cfd46761a494cea333021c0d742178442085c95f51958bc2237a8c8c3470f4145a629c9168904f1dfc3cd8826a31f332c0588b3aa31b0d1c4785185a85e0f741da8ba6a2eb31dc990516f898a21023d9c7b3027945b610382091025452e718941f1b0d440637c91008fdf394c9cd914a802f1fbc00b486b877221ac9ca45938b264fca408c45b094611ba3c4c81129a113363c484cca2c7188c35a48c38ae614021f3d47904990d5e1d183e6863316741db86fb068e21dc9df80dd117a230c1548811104608b41ab831888d70e6c235515d8d121f028aac3b9247e02bc05592250a3620748ad915721b3452486c514d98ee183a855d0ab0835451ea8191f50d79451643687c10772517c3d0513b928a46c2257c72d098a12ba4bdc92f12f5389e12783c9073e1dcc74286711d9e157471393cea26f123c2375131a8e205aa13ac76704e943d63b386f0a1df114c43650dd98ee1d9286cd36b119a193c08e80e30df6264a4c7c6fb131d1d2e1d5874b26d24f3a861c0dd236942b61ff801b00320162855c2f32149084612783cd042142963159091a5520aa2846c11d031541e61a0824ca0ef1b541a48890a0e7055c13b506d910e373a831c3b31e5d195e3b3837b0cae3d6e2eb8f5aa09341245d9478b8e0e31dc4a2878a9eb71a4c1744185858606141d18f5aa0c334547e28dcca093213c5fc503d96060ac457650138f863e624a8c25500551bc606d86930d1e0c743388ecf1ffa243436089510de13bee77d8b34a0230e7c852427586f61a5c9f789a50aaa19a413a86b4a01f1bcc4a88c76a0130dec3b389a50cd246c2803c58d24123cfa7bac27f284e1d2a4a8c6090bf63dd22eaced712a110362aa80ea8817103420585d4a00b38fc65b4fff93f221b45204ffd8ece3b3c1bd831d01b618a449b4ed78e620f5479a824f074639e49d180f1021a24d48ea8ed682a312940a8497b849e0e7c1e587310d2e1dbc73f85650ebe25ec6394f5ba2be) (ReplayFast.packedGroup 6 0x5f4145871106820ce2150c0f7024e14dc4508e2284b703dc1d582e3045a06fc12d82a10a6f0f6410487e285433e3c07b425b9c46232c32b8c491ae508b611680f7038207c47e4422d87b207c45a58b61158a09d410440f785420e9c11688fb2b1a096c6658ced03e22bd407b8cbb131e45d207bc25b045a0a841d392af0cde12dc36688fb19da4da467385812b1a332c1dc866519d23384397834d01ee05f45c888bd22b2328a12dc1e90a6d03de7239291021603dc12d45378ab60a841d3822d255e1b7c37286cd0cde4da425b958d0ffa2f746f283c50cca37ac6ee91591a3a252430a86b70a6e188c31389cf0552430c6cd47fda36a0e5c2ad82a1045a1ff446f8913179a1becad4881d22ae23ba489c34d02fa22f41588ba691bf237c2ad898f18bd237e150822d069a05f446f88bd874e4abc36f86e50cde25244aa86150a6d1ff6150822d0cde4da4643855b07720a841d3822d255e1b346468665898a4e54a8288ba8ab70a841d3822d05c723ec649422d85c633640fd822d19950b8e0fd81e905c515461d389b91f690b8e5a982e31b362f742a88df30df6374c2ce83bd03e22cec8c7886d0f821f1c8ad9157107223343ab8ddd08b644da2a8c2a1074e1d9c419884d1bd6379422980dd1bba039c68e81b10d2e13968df863105510b8e5a98bdd1ba607c459d82a1069a195c6f983c50b3a0b0c1d3886d0f82456c8ab81d7119a055c06e84e51a3a0f348dd412382460f142ce95830ea605a437b87fd0f750a860fd81e905420b8c0f88af5096e32c4665834907122e442a88ced0b3a44c40b588bd0ef64ccc65d881d103e05f437a867f22b61f0c466941f01ba339c29c8ce10a5e45644848ca28aa31d9c433890d0d9a339c14c916f1976484c67442e3999608b466c42a183f60a848d682a11ac60b8c2a884b7121a36340f88b190ab651bca3a455b85420b8c6b18551096e24340f88b190cca33fc6c6859d072e19d43318aab02ae08d40a0883e8aa3358c1168d72854307ec0f48c6b05c607c42ad8913096e243448f855128de2de462f82a11925247e171855b122612dc48f890d8cde1d9c1bd88fb121a0d9c349875f0c461aca48fc2b1123e156c6869131174d247e7298d46922730641168bf722620c6c49d80cf1c39156e0f4855a907f15f448f455b8ab631aa40dc8bb2b05203e852841e81b3011406c480581e250422adc8050ab646d4171857d16a619bc5bc84b706920e442ce92250ef6198c999881d0dea055c33f915b0282233406080dd133a30fa402c2e31196324a2adc2b118d50b261b4855a82830b240a0939c89cb456c96642e383f60b8a0e4c2bf03910b8e0f8883f28de0b8c6b18d55163236142728cff100a363437d877b235920163a6876703c2203c4438d8689cb0ac46b142e383d20e4441f946f03e2139440d8de51be62f7459d8d9b0dae04ec15f86fb05c64aac402481b89ca20fc0f88551189e202e405816b2262207ca348db0901736ec3ee8e348aa32cac562913116c1139641f946f03e21d9c27285511bca347459d8d9b03c20afc3ca8dea8aa3139441f81f115ba1d9ca378551179a2e9c60482bf03c21e5460745518aa23e5c4898d0c8aa30dec3b385510cde12dc43388fb280e0d9c72480a7101636c418d8e3090173dbc8b78db68aa308b462444e583e252941c8883f28de09241588de517ba2cec6cd86d702760ef415f82e3100a202c409881b0aa21392627cbcd0fba302241fcc4f107e07c469d8c6b19260d2456e9225103e1f0ca0f8c869a771d9c13a9213161234ec8b78d409afb05f47b68487122a159c19f8e730a6520fe0f48d7d1ca60ac441f4e53856237ca6bec28903e21d9c1bd83d124263d6c6be866f096e219c72480a7056237948d08b3a9c933db448a87609afb31240b38de51676463c8d04c49969638648b78e1c9833366c1168da896a708b463d493b9be608b4711491f8cde12dc060491396121f7469d49038ece0dec18e80db0c522432238c76708e1232e3b3837b1eb6232a46fc2b1187d0306060878a917b32c45508ce8907f2f74403d1591bb91fbe29c89090a5d1e56729879523451e2e243878987ea11840154727826a264a378c597122519d61a48c4e861b0f542d2830d0eca1a6c34c8537126e19d446f893a861b0eb42c287050e160c3449d86150dc719d429b4315a5ee0cfa104c22d02ce082418a86e31a1a33fca9f8d3b110e3504419898f1a8d1b8e3718c930e5a0edc0d99159120636b41a391548dc719c43b3837b1d763b3c2aa8c4f126e1a4c3714315862a30fc6499159190119966c691591af90c56338876706f60f4490986571d763b3c6c38cff1afa1554379859708b61d8c63b867f062908260f88b1916123eb40f8953f16b20ed4338878b1d9e47f43668b5308b6039c1048b2b1e52114c5ad883316c21a1437d8fc5107e22f4250878f0e4e1af2229d26f234a3aa2104d53f0ce20d3460c840282cf0b3c116820928de059c75d857d236a114c30887892351184675d857d059e3b3c08d83ab0ce21bc45e68c090cca3dbc40580a710360a041418e530c120dcc4928c0e88a73b3c3668ebb0afa19c42298d3b0fba3432229c38908a636c471292110f9e1f0c403953b273e0b82229c7dd283e114c6d643158bf61af4250843e851718448c24167859e0824a37822d03e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c43d8bab1046195c5cc8645287e2aca322c1f11405048e1d98f4f0cae2e62003c0830a062d9c2c881231a3e0edc3228b0b071a3cbc2d894c729ee0d1c437887100ae343c3e1876922a254ec6a4811d006a025c9d080070479048e4198591036a2d4c1db8b570b62531ca7b886f10e221ec02b91570f86208c5ac8b61130a310c39693a1024620643388099074e2bf41a6832d169526164198b57013216442d8887b10462d8443887c310de455ca6383b729ee015c0da8503130a1cb49d0812317ee20661c691512a76206408e8035012e001a5fbcb57159926166528b0d130a2cc469f4b61a81650fc5864b5980162974a05872d076e16440da85b1298e53dc437887110f6015c8ab87c3024627ac1c6953b1466098440c4b5790660e9c0f881450efa002c52e940b14960b0c1a6907496a720cc04c83a70b22140c4ba8d191a4216c41e2940b289253dc43788711a0a015c3e1834d065a2cac57f8a4d1662326c3388b4ba6fe3fcc8a94b31872e55bc0548727838a00d43934b2b83e22932322c1f114b5001e3228006958b12542c94aab874e1d224cec5df2831265e0f58a60810707a4041498b860a13cca9a495f801a4c5c73d408383d6020a49dc8710955020e0418a20923f1d9c426491987c616c20f7c3f303dd244e59e8b3515d23e2459b415382a64c92477c6f9131523ae59a84a71661237e37e8a7c91b33b9c6c948bd8da62b6a45bc1dd261522b62c685ae91431f0c3c181311e19020e0f480828dcf1e8c0614143874e1b9a096d30b028604b4989480bab1250fa403c2b115dd1ff635e82530c421a720c4c58f0b1a2d5a0c2c3d72522275c3878189115902ee2c68f3c8107020c5248083030a1ff47fe81e513d61ff451983a711f6195c52880bb2322292a3feca5d0ffa102c51547fd83ca27ac52e858f1e9205dc4518f2f28161bd41a0895f14951b9e37392ae830b020c52d959714ba1ff40058a2b03ca27ac255887110f60614411943f14951ff60418a5b2b2e29741c78a3314a607942c689eb0c1a23dc5288a550e3628ac2558871085f1f0c8af842e8e371624332c4cf07d23d2a217cf990a990b4637c959e81070b4404183b514ce16342178a6d0b5207944f682b1146a0eac7b084ab1e5e21c41a387c314be54ec46587670ce2029c12d8744885f3f14460884b056212ac7b08a3488171be445142d1810629ac332838f14ce163447b8a69076a4ca48d9959714da1cac46c81b3056228d47b084ab10e221d442e87c322be20d41a38ffb14be1b3c3928175032203741688a6508b6274499384cb08150b4653383e914c623e4203842e85230ac465640838e36020c0058a2b1ffa12ac43791571caa28c2041c3d900b607941d381b90b560f5c47d865706f620cc3b382d101b60c74349800d126e020c3a28e8d0d3e1a8c7798f930522569422b819a80b70f6406485b10562547c437805b147d03262c780c88fc70d1c50f474b8df2104238dc1e5145e0e3c1da94bb1ec20e8c2c588f7095621c479e915f06820d1c7fd85bd1fc61b34ac989f88cf73b647be814d099e14e49898a9c8ccb07944f6462d85f6030a308c70d0e0e2504170460987824e4a2adc94d054d14de39583e50332515c91f44538d021a0c43f43f78c021ad21dfc16f28c10d8e32980c086b3194c1b142e387ee00aa170d1e707e6168a0c6c36925fd007600e801903190a861d78384853301241ff4247833e06aca4141c99c6643e20b3c0bf1d11049e082833481ef03dc1d581270e9a19c40b380c722fe030c9bf84b723060dcc12981c92a7e24dc17a87a30c763c8c4cb867f0c5a18ac8f281e90122046422b80dd0a7e317c5bc93d51919072607b81670186012c9a9917e82cf07ec07b81672a7e0724109cff3188107260e481271a3a201c3f1420986e60d340be93430bda246411d9254839308243f1416781ee07c433881270e5a059c62089c70426029c7c7946f03d252940e4857d0532358c59d8d9b17ba1bec1c983bf057e091c327429981ee3d5c366812705422f346008bbb0b320a62150c127077207c417082a1024e167407b8f570d9a0a62170d23f16550a661c486fb05c222dc9df41c981ee059c0f48f8f28de271c0538c41042607c40e48299158a2eec5e68f6f18110a660f8812705320a861ac8b188533049c1c4859d0e9a202c5958b590df60afc36b9425277d059e0f4816718d608261048c7a85171c5ca2685390c5e3b2a123c2471175059e5ee8bf702ce2eea116c57d0e95049e0f4822d024e0a2c0fd8df2851703dc33881f107561d9c7678ebb0aaa15f49f781fb17ba366c6ee8de51a3a039c2298deb1066096c05381c99676366c6f2946f0392358a12dc281050618241b9871a845b03dc0f8812703f637cc59d88cb06f6195c33887671bca358c7678ebb24261bcc4758dea824f07a409380f7075608b4063867b230623ec60a8dbb1c5a351c0f8834716c20e34145422d824e3af41ec80f7045a096c60a8e231b7608241a388e9138d096e1ec80f70ece3b3c75d86cd0aaa15f49f7825b041236a470c8887053238744198d7284b703dc3b38ecf06f619c43088bbb126e1a4c7ed422d81ee07c41ec8ac516c22d2c3b382091fbe3aea093c1e9045a0e3407b83ab04b60a84063867b22fe16049bf84b711f6049c1bc837304a630546a38e2d1afa) (q (ReplayFast.packedGroup 6 0x1644a6394c101ce2a7c47b8aa2818b03147b0405b828620cca6380dd00b612dc17080c7130a1132170c2b1298e039c1e0924d19c9016e005805a841b07c41e094c7249a2a92104c2bd02b20b8421b820909b614e43fa8eaf041a25c2104c5ab0eee4d0c3fa81f10b060e8c339937f018e059c22692552b5a3a741048caf1369160e3b285911172244c8ac954311ee37d221bc3c10b22050c3b285b1289253dc3fa886f10e2038c0738157096e455c3e189ab1bc24a7432789d30dea10dc59a834d16624dc42c18cc48ecb37648ac8de885c30af40ac88330b4a23942b68acd1ec219cc06382190b0612dc74e85e10eca1a4c17086e123292b3626d897187821644a2485b129ee039c4388b351bbe26ac3e19543091915b62b68e6e91cb20cc47283a31ec219cc9bf80c70432059c74e844d0bc24d0c4da925491cb164447288b99bbe37647c28cc48feb0f04a2480e71505160e1b9836726fe3d8215ec083057a0562226c6e71ec10af65bb844d0af6133c56682bd0a720fa42c187f5041a3d823fac2b115622e4c5c58b8708d621c4456458383e2308ca6b444d889a0af456687f52686160c1d1937f0186031c74e86e704a2094c8f089b50dea17844518b7c8b0722e44b9858305621da45ca48b98b1a25c22c1d4fd076a217415894ca889b22e456642fd8d3a188435e40c58b4a1cc41d28583018a12dc0db82190ce64dfc0618e9d089a17841b982fd1cee3a7c349876495fb129cacc4acd857a2f7c5668ab905ea133c29c857b15f711ac4388fa485eb0e6c17a4acd83e2282217acbd91d3223da15ec2bd074e4abc337936910661fd45be897326fe030c373825105fa087c17a80910a7e322a4b9c3b527421a144b8c2b1171522e60f887f58016535a15ec83317c222e44198be10d0a2f5a15ac1f1145508ae59a9159167d070e05781390385056615e81fb057a001c0418b970b2225c467983b7045634041c793292b2e23dc8ad8d03229e076402b815919fa12ac0ad88710f86062c0f88afa82b3015c67d838f12e2393467895a9068e056440f8a130f861b340c58f4515f508ae0038cf301062e5c1db822b04ba0af44b881f115f60e344b984ab298e53dc43887c3038e071404b80350f5e1fd415a4973800e33cc11582bd03e22bec1c68083172e0edc2c881b512e21c9c4b98d030e5a18b467b8cf91e7e116c252886f10e22124a6a840f22b61f0c35f80e501c2453c0e38125015e20024b9c00701062e5c4b882bd03e22bec3938cfb019e33f2393c38d076e16442d88123298e2174a7b887101ca03841a387c30e4e071a115c2bd000e08ac0fd8cf28eab015c598422b800e325c3aa8afb072e020c5cb859112e20edc11589731a0108ae0038083172e0edc3aa8afb192e0af4115874b09564634681887119e21f0c1e8886d2ade0dec3b38cf7014e3d6c433866f096e3922115c0070eaa2bec64b82bd01062e5c2c8897119fa250c67d822b19ee21b43e188711e7e33e2115c00701062e5c0678d03131e33c40be81410a72325c41f866f096e0fa41f9801919f233d411584a720be09a488c4943876e16442d894c71e5e53dc4388057068e1f0c598475583e20af60038a4884cb0e8c4a185b083bf05240d74123876e1644437887122b61f0c8a781d922a254ec09c81350ea9001e56681fb000e2b3409181f31ec212ac4388351073a077a091c083000e2b34519812306a20e7457e83990b2206d439585b110e21f0c8af861b038e1cec15e82c304ca292c1de87fe95fb07cc4f5420d899e4d0c0a683a3096e4dfc06186730af64c4c128821f018208344d99198959b020c0038afd159a2caa5a5d1732b512b36003838f0b220edc994915b229e076447b81b50e5616c479e887106820d1c3e1915f0b9212347fd86cd159a0e940a293b518652cae4ba8083000e2bf42c885b110e21f0c8af8b2b15fe0e6c0e3928325d21b3468c8b4b0746564c68283bd29ee1234a244b4ba0f609ac64d4afd97362bf45a58ee90b612d2e5a98ab3071e21c45a587c322be0e8c0e3854d04d62dfa5a9d59717560e940a2857f1cde2d2c2558ba50a72133c2b6809f1d292d2e1c7887110f6457c4118ffb2b521b34ac98b9895fb565c5d5838f0e6e2e8c75f88f7116a162c4118ba52b521da45cc4985812204624c0c3a3076e16442d88f2f1c8a21c24b9d32911ee456c8a781d90c8b5014246c057211a0712003c083000e048c24681fb14b512360f981fb1cba1dccac686450b2216c443887c310de455c8ad839d091a25cc1e38f611c7e560c688497394ba560c4c246458b2216c4437915b0cae20cc52b448d8b2216c443887c310de456c281800b14ba0f14a058411119a4dac37a805702ae0d2c57e8d0912e62cc464c412383f6280a04fc5a50e62133c1f49343036e07c42bf8e6f001603542b883f1013d001e04180070246191468f8d43076e12343a58d48891b0edc4c08591036a16c4a6394f710de21c40ab805702b6058442c87c31a1e0b0c1a683d1067234e40708a5b091a13140f88b0b22a254ec3d9c0350f65123637a850b091a125c2498407102e34ac25e8fbf0eb23ec2322c645076e2d2c61e874b18852d2e32283b729ee195c61e8161186526166508d308c8b346c322881990de12aa322d15b22ae38fcac18d050cae3482091cb9b17522e942c581230b62) (ReplayFast.packedGroup 6 0xbb638b912b21a2439c18886f914f90bae39883d51e6a0e8c06382eb2af231ca175c3a3049e031c05c8b5505060bb4175802a992f4e84208944928aa53da2f0c6970b4a47dc382870b1282392c1f985e08cf308dc33c4c8b8b1a313c643cf39178d31fe6da8f85197d31e62c68b8a88c32c7caa88cb681730954078846101720292175c0f505d5313e2c58784989346bc8538c438c6214ba5d5c10f215e429c3f994dd1ddd1d661ea87590e0a2eaa371c5d70bb21b8a380c701142930f614b917116d50c061618fab004a0c02096c12d09eb1fcc27a830498674f9c4384c238b1e38aa45bc8b71cc13066214910497ef155c9d74bab929a3b125ccd5271db525464a892e28a13426428490fc972f426c284910296ef4dbc7b58ec296e7287c30b8a3096cf0f4c0dc92d5126e0c0a5b0c23725f92d662d58b5896bb457cab9957115ce502c57c4b59a572288a43cc2a310f23ada5abc9d92396254e4a9852a8dcb12dc1d3866f255e1b9436f89490c2a0aa435b8627126d2d5612783a323a9257e039895e96a71a4c31f4b2b8ed62132566d249091912ce7e78be080b7082402d81fb1455082602d820903f612ca4d4d40b16492396a058ae68967020c0ac88e5135207cc0058151096527864368fd6935f23cc4c049a9801623940f9883306970f042c88985135226b4a7b957b2816055c37a834b146d26b62c888f293530f04a7b957b2816055c37a834b13dd261652388f313f923960fd88e5001607cc4f28a010c1a2852472c46703e607ec419800b11ca21c43e1951891cb558c2d8420980b607ec10445c7969e502c591420982b2171c02d8f3b04123e3454e42098b2207ccac68985099e15ec29c88e5041211ac911498583e6563400589850782512407387f51cfa2a7a4c2c591130327ec4fc8f8513d123960b289fc8b8f016c04185c690bf02347ba45c783f6171a322cc1728162f3a2e3ca0d1e7619140058f7b140216c41cc887111ee457c5089571099e14e40a685c68e0328045088f1d1f091916ac68a148b7b163c25389ac865b2844ab188f680b7059c0ac808300b60cb45bb444d91ca2d72196c15118fd016e0b3805b18f1083656488f5157d070e3228dde82cf059c0e1815901060cb410685bd089a1c023fecdb3131e38da226c1510ffa1da422647fd8b2216c443d88230ffa2c9442f8b548ffb2604a1f8dae8e0305441588ce30e02565c3b48ce48e0316442d8887b0562208c7e145bd90660544226c3c1249a32121e7c5910b6221bc344951e841b0f3c10681f129820f042c8924d10ba0ac4a8f83470ed228da196c1670386056402d8083065a11342de81590b224ca48ad92110d8b0ac466b45bd87463cc41e08591289216c442e80e710e20d0470a85bd1691113641983c10b2251242d880e710de1a2470b432d828a0f3c19684cf013214e40f8857f1cde3a5404f8a9b2b2e2a72196c591041a27840f88253953623dc54c420d906608320e1c05b0386059c0ac8253065a0564226815109b60f0459a89ab05e9191659a860d198911360a880991bbd106600589f1150e183451c432d8132136c1e08dd513522ccc17ac39b0b22512432294f684a702640a68539099e07c42bf83cf1cde3a5404f8a811f5e2a2434488a88387016c0ac816704a6070c39583c10b2206d4a2494f70b62039c43887c3166a0e6c36285c90919070e129859105ea10640e185b110de456c9088dde838719c441983c12892039c6ec85910b6221c43e1886f22ae456c1e0944901ce037c1d18b35135637844e981c3069a0cb486c8ff1050510661e08591289216c407388710f863bea17acdd510663bc2129c25305ea0f3e0f88f6085eb16440f882bd94723e14542425384a607c45434253906607c400581450efa07c4544940b14de0b0c1a68c2082cf020c0ac805b057a106422682f502ce0f3c129465d87460e3c438887b0cba16f21e7d597071e0ed41e782650b1a1c04a1f956d0ed22f1a380c81f10421114a6143cf95921da455b83cf157d094e158838f2b2e2e543b48b832b5220844258f9482cf016c0418159057a0bd420c83b526862af4acb8bfb0ed22f141a38199247e194c05382b117120e8c7b081671d3a0a0c1ff82531dba4952132cf2f068209922d7c2b1171110662268bf905ea2b1c1da8419182e23d460144198ed22f3c20c8c02889b20cc7bd85b110de455c5be8fc516e50bd60f8800b29d90af6041805b17aa056415e8bdf141207c417a84db17be07c455c839b03661cac5eb8e9908b63d4c17b884910e21f0c8af81c70e02071217ac2f515710af65ea883317c24fe44d78bd680b7016c15e81590b5e28ac22687fc91cb565c5af47fd83e21ff41e0859128923cf415880e70682337c1328b508ffb0f047a18e28889b28ac25b8143074e23ec1e082e1018e1134048811901ba51222d7c05b057a05641e08ff92891160e2d78dc88adb0ac451f42099546456455640c5a2b2370202dc209057a056404185ab00b603143bb8583041a15b23fac0e71545160e1d18f61096e19cc9bf87fd2b5903160ac82bd0412016c2d29343018a15b41d18f610ce64dfc063821902ce3a7492a85e102f626d4953844c8adb10dc267857b0a721644a6385b101ce21c41588aef08d6338a21bc591298e16c415880e710e2338c75c8cdc818b016c2b681f1018a))) (q (ReplayFast.packedGroup 6 0x90a14fc00d2ada28bc5ac85b110de21c4518829f06f23fa430d86cd16b90a7e006829f0cfe30f214fcec50556175ca6e94ad1c010a6e06585ab001a07349ec877303e6065c0d0828b007a304c2d8887122be28bc4ee86d325d22d72113d3050d2a1a447db40cb844e06842d5800d039a080401e819705160a6c29f80cb1e190a6e5158c130cf50a2e1e682c3294248c493a82370c664c9495f86c1004a094ea1d80ee839b0e948ec403d839a00f2113c4f309e9073600683a71066195c3b38c4f27b24fbc0d885550dea089c3a3403d801a16ac0d0803c83370af45434185877a236201ec0330c820802019c69707aa0e94019803d18424afc98681cd101a103201ec37913724c1473794dc80671a5c1ea8633060a3fa473c8ec5295a4d22006c1e903ca00cc00681eb0b563e4c9de8033001a3a440d380f9027e066c0c28655007a11420cdc033001a3a4407c813f05e2069c0cd8ea5114a0c14a7386c107ed066e515858b0066003474880f9027e16ac17883d3034e1cc40dc82c302ea49d417687070e1a0a6c151838703363e6c45b83331ed631dc31f865f09821adc111c65316b2327c517419b9456162c3f983050d9a1edc2fa86010d6e12842d9887122be45f4517400d80664ef4019819b1d6200cc17882530516088c7cd8e61053e3a9400682e507e24b82172c3f10b562d64511902b07ea1302111c0330e62066c188865505e21c14385822301f603e409f825305161c2c7c5900d0eb2181ca75422387a606e417782e5044603ba188c03305e2094c1458ea5101a03ec07c813f0fe653ac806419b8066094c1888191031e066c178828b1d4a0f4c84792f11fd21b0473282a8862303e407d813f29e10a2e1618175069a48c40c894f101f204fa129c1e500663bcc07d80f9027e06ac14582f106221c3c161817524ea0bb4151838701b61fcc18284f30b5628ac2c5854909d217d435b84b1143226bc129431180663bcc07d80f9027e06ac1888451a9ce40321fbcfcd0e310c461888a2b0b1600cc77981eb05e21bd407d80f9027e06ac8068fe9044f1b342d888730f1e089a188c0331de621e417883d30caa1c1438582231cca156a178c5a901d50bb6161824485174ef401942278e52077e3f18a2080a72b441a38ad280670794029803305860d340ce817524ea08dca1881df060a00f4452865525e9077e161834d02ea49d411b943125fa00fc32a403380a60b0c1a6817524ea08dca18831103d616ac3bb81df033606bc38992fd029a05242ed822721e240dc851913d219200cc212840083bf014c1a6831103d616ac3bb81df03423c320efc2c3069a05d493a823728621b0497e8ec70a7e14e4151929b07ee20320cdc17703be1952029c31103d616ac3bb845105da06ac0ca81a7033e0a2c02984df1f36066c4ef855f05cf1554280419b8b5600641f884c1083a4484ad2819a80a70f4c90a865500a60a7e26783f10fe1014e2d5831103d61ddc02984c1228d014e32a85ab062207ac3bb83d3242a0a7c28181cf084a40dc851908900a6432214fc0fb0b4e0f4c0dc89830446095c14f867d0d721ad45ab84c085170bb40ca845103d60f4c0dc82e705e24b54145865515950a2e0f583110b56006c2328607159606e42d392c105164a9a176c4510a2a195418881eb0b561ddc17684510a2a19540f58a2b18461bf228ac31103d616ac3bb8451029214545158c2305da07ac37ec4a1111a16ca28ac177172e1452176ca2b0e2e2dcc1764655a6861efa26fc717145616ac3bb8655227a44fc36986f91559114622884de8cf721442d8445188a22d649a183ed0f7d11465558c73062207ac2d587770cf628ac38b8c2308a244fc37c86fd18fe2ab2228c7170b5606ac2a482ed08a242ea33dc31118e607ac2da887122be21bc8ab8a270cf64c0c50f4c738a2a31cc1f48b5898e714543668311259253746398a2b0c6a1952639c3d302ee48549a187bf02922e5c0d5852f07da0c225cbcb6716b12aae5558f9b07ea1efa176c2ed225644848d78197172d2d9e29f808f035d0c4639783a706220b0c0ba834d2462391c93a8255046e04fc5b34c1f9bae185c6c94a999ffe2a625b9cd0b08160b32565ca2b0b1622342d84aab945621442da49858306375a446c8710f8621bc8ab858b0d6239544c28a9c90a321bc8ab8b7286230c4426fc4df1455195653b940b155118d625584c51e3d137e26f84aa86230c4432a834103d618d232ac3d3242a03ec07c813f268605dc32a81af06662d6428a465583d60c4429f86548d633f84540465596b216d4438887b0f86208ca868c1f183a50fc5654635944a279c50c8a210caa28c2188c177074e4abc371866f0dbe252430a85e7062206ac31a86b70c46223231ac4a10a2b137c2da4311874e4abc1e992150b4e05dc07d80f9027e160433786e30dbe252430a85e706221adc31186270c4a0a9c29983790ace41d424344df90de455c518929d143d0c460f584a106221bd42da886f22ae032451093bf14610c461d392af0dbe1b8c4a486150bce0f4c90a80fb01f204fc0bb8311035e14bc9b0837923910c4655586b109420e9c95786df0dc6252430a85e70d9a16041e9921501ba02640bb85a70e5e06e42da886f23660c448d78533098616d4438885110de455c26f8aa9253a29da188c635080a145422c84f1144d) (q (ReplayFast.packedGroup 6 0x16c4451886f16be3c1459741d183a20a6c1db838b0b2201f41d382cf0b62531c42e94f710de21c406e834100ae20dc18680330dca2b8462e942916461d2c11e826104c6229c4d4429b80fa0d6c59b829b1f2e195c59c8887163d07460e8849100fa0edc1cb8591074e0b3c2d894c710ba53dc437887101ba015c8ab87c3061a55bc436803304c21b9470d8e55047911462c885b1298e228c437887101ba456c3e1886d08a238fc710449183a201f4144849102471cb41db83970b2206d42d894c7274253dc437887118ba015c3e185c916622b140914491876e0e5c2c883a70b62531c42e94f710e203741a081570f8655444368131061a0d1c4ab89430a06114422ec2c3079a18cca508b610669114653e86e51b550c3634b876709ca561a0e8c07d03a20d6c1868de9078a1044a7b940b0dea055ca508d9683a3114403e830d078a0d6c2c885b1082253dc43786f502ae455ca5088ef0a064a740e8445180fa0c341ad8591074e16c454488710f8655bcaa8898508a2029c098866f0dc612dc2c092af01ba121c36686df28921fcc22f8949077a18d42a88d9f1bde115638889ce88a32a243728984861b16441d388fb1f2e195c18685b110e21f0c4368d9320da374214dcb3f078a1044a0594f70dea2c7c0ab94a083a316442d888710f860e5c0da944929ee015c59881d1137901f6006807d05362e4c5588a0103f62e1422895971729114600681fb170a0e6c2288b8c853701f414d845d08aa27a457c81fb2b2e2ba2244cf3f15d91156167828900fa0a6c196839b0b2212240fd8454891323dc520445d8536164403e830d08ba2bc457494fd11ed1176167830d05120cb41cd859108ab23dc6634361a00a3322196c3b707361cac2c881b50b62531ca7b88710f86457c2e481c5038e12348be873b024604e404b85f109ba1ebc30c888f08ba116c32d429b985a01f6006807d05362b04563839912fe2afa14dc07d001a115414d83e31ef616c214dc32d08aa01f400683610d2e18341cb848917e62ff425b858d0b6221c443d87c322be208cab7873b287e029c3298bc91c960a6a244c39708a10d860fd8360865b11541cb807d001a16ac100830d0659115603e800d16f5114698488f7116a162c3c2858d10461da4a1f8bc686c33a64113407d80fa2b7c2c885b110e2457c45e957080fb16442d8887122be1f0c1cb836100f9005e2c885b110e221bc0da94f7289217244098057002d103643887c322be0d867cc873a85373db435b85fd1ce101f603e803283a31cb42e4407d83f6074403e8de683a316442d888710f865544098956f072e21bc8ad82cf076e531c797914f04c203741a0805703a2231414d942919290a6e8ab8dbd272a08f20e8c69708a239e4154837906d60a6a03ec1fb0b2216c443887c310de455c8ad89b700fa37d41e2940b26d623349ca875480fb07ec2c885b110e21f0c4368dd5096e26dcaa88135026255bc05480ad10de21640da83d50d2e377c20682c313ae0d346f684c508a20d842c981d103aa055c0af934f066a1dfc37a87070c621e6ca5f8941080e122424886b71b9201f48178455223507460e884930a1911461a682c329ee51240ab80dd269e39e41b594c4881b1a5c1ea81fb0b2216c443887c310da375425b956f014e36741de944901ba046415481a717550c462c8891883c3169407581e10d2e0c421fbd28910ee2b3432743878c9e4dac44086f51ef10c4635b863d0eb10c361ce835121d90c062c885b110e206d4395839b11ee172417a42ed971a2ac45c9839b18f223da15ec58d157d097e1de82f4839b457c45086cd0399089e5ec8f851709073694195711561027e5178a190c1a289201ec6cd1e1900ce006803306a20d340d58195033e16ac0e68201013e089c9a1803d04be29bca058a8884bf00340198351069a06ac0ca819f0b560734100809f044e4d0c01e82ed068223fc2c885b110ba21bc1c58911185d00f63be830d01aa00f412f83d525c62544154837904ae010c34d8fb4844f00cc1a885ab001a080404f8585033e1df41a683411456089c15e89fe844f2134302837106f2089a177c3bd02c253da15ec2bd18aa221c63442bd8b160edca7b885d02c20af2176c00d13fd0a8e0b08662813f00cc1a8800d069a027c15142e585523d7435d409f801a0d442d5820112fa07340cf81ab069a0d0417282ed0afe027c26789770d190bb64ff85910b6221c443d915f104652e4a17824d071630b2172ca2b189e16c4437887b22b6208c1728c551c7e2db2172c9ff285e38fc15ec38b1839090e8d782430c4e115a01ed1af1886090a019c03d00661362151d56d143e28845188423145d00f616185ab001a073401e82a3031e0a7ca5092750ad2158c1c183810e6a3d64295804706010a8e3f99324853f0b0c91880cb027d00ce00685ab00663e041ea8201028a1df42c28c2106f20b1c14f40338b5600340e690ed0b560034100814500650a7e982869b0d32399449b94e91ccd0a6e98082a306050a2ea93863e819706f47fb403d807a00342d581970342073414580cb27b207cc3b9829b0a7215146098a2b053e3fa43668a2f16b216c4acc8b5d10e10a7e00683c90b6221bc8ab8a310c2e0a5c5b5429b8b5600340e680cb032e0684145803d053614fc2d5800d039a0f240f993d90ee60a7a151d4dd0032) (ReplayFast.packedGroup 6 0x16cc3858be30942078214dcbcf0c1a565c5e285e117a108de60b85e117f106c6065810f00fa00cc0f8803d029a00345c98b8b02260d340528b8f0956073443841138b1a0e34a658b83053e50745098539099e2084366931310963cfc5c440cb801a00f4087807d00fe0264065829e821f00f403e800d006607ec0f88b8515720e5c0878bdf0c1a2f540898bdb030b103425541138af62f7c29c84cf15f5043e0fd81f109262ae2029c07f170a2e0c595940b172900f603e8033007a043c0898053069a06140f8814d0b220edc1c5932922b6076406e95970b6221c48af8ae122fa39e43668fe8830b01fc0f88ade80a700cc0f8803d021e061456f81fb076e16440298f3c830b00f4089810f006601f40f88099123e0e2c1db859110ba53dc14d831315a1044e087803d076e00cc03e81f10b2205340898af72652565c8ad8af903b20f5434b80dd05520aac1bc836b04ae0614573834d046e2ddc980418580fa00cc0f8810f007a044c57b959715f22bbca7e85912652456c8a795a902c22084579884b0bc21222089c84d26d201fc48f86a115ce0c6457c410f807a0edc167807d036a136c1c6811307c600cc08782c3069a48c41e6807d00fe044c01e814d1e1a1ba43708949100a0edc26d82cf29ee06c40ab808d124d043e089803d071a0edc01982cf00fa06d426d810f07c6136c1678185066e2074271930a821f01f401e810f0226050c48f83b70b2216c479794f708a221c418987c310da31621f1c72b07ca45b417a41b1876e16442d894c729ee21c406e80570f864544a9d886d023a00d405380a9027a04643d884b713921de2089c03d00fa00cc0f881b10aa1043e01e838d00660b3c03e81f109b64d0c04c80a5021e044c19bc3b70b22061440e881f1042456c3e1884b229e07648a8953b10da16cc06e8057023a029c05680a9094204f408c87b1011a021c3bc802b017227220c2d43f18c1043e167807d013200f41c6803303e2164426d93fb229e0614087850c830b00cc167807d007a16440f8809909b6145465e8ce3131e3cfc67785e119b500f603e803303e207ec0c282c300fe0d3491880a5007a2ba459e8b39073212ac438915f10aa45f439d8b330d9a194c2bd84b7025b04b4060403d80fa00cc0fd818500fe02942c89543007a0cdc2d8807d00fe00cc0fd954308190cde0fd807f079a0d3416184dd10de21c4a1487c31bea071c43680a71baa12dc30880eb2a160cdc7b68237128100f603e818500fe00cc0fd9543014a0d340a68ccd199212ac438915f007a45f212fc40713a10616019807d03e207ec2c8818515d2139429c8099167a16c443788711222457c59f88550bc22cca0c2c03303f6164403e818508ba097c2af85b107c6117212fc1fb0286247c2d8886f10e2455c3e1886d183e37420c2c033059e07ec2c8807d0a72133c04c825f0afe18342ad85b12a86136c0c2886e8aff026429c81fb0b2216c4437887112221f0c6fa886d0bc2375212fc4db196e258c12f8ccc830b21c40c285638f86137a2afcded05de36722adc3c5077a367c2f08d92830b21bc438915b22be11ac0eb857b0309044e08781128aa3164416784db0b621456a7e886f10e2456c3e1914f185a14361db859109be4ca227ac4ab1ba1139658f82ef1671122e0ec81d700ae047409e87b10ef226640b089b082270edc2c883e509be122a087c14d0f861f2c40f88b52a363fec1a0803c814b4d0c29c814d05860d341e6923102fa273c4aa8f0d035e1c243748113011a043c4a685e700560aac32680a489bf456c39581b503b245b424644dd895637b222eccb705de332222acaf7287e32f21b0c2ef14f50d6e366959314f9094e8ab929d146d081e5e78c170c2e304203ec07d03e200ca06ac77d061a035492b41d193a6378203ec00d00fa07441038ab104a62e541ad8f9705cb195c5c2829f989e2e0ca65906284a70744103800d00fa0d6c5c283b928161d2c5c18253171d081e0e8807d03620a7c57c8f970cae2bcc1778ae683630d6c2c883a70b6221bc8ad82070d2e1d9c7cb8657237e06c4311863105ca0d82103c5910b6221ec41188710f8621bc8ad82cf06b60e9c22a84d9076e0e34a63914f22a254ec910801300ae055c098811d006a025c1a0820708ba1d2c65f44d9999e3324258c3c50e9511562c885b110f6208c43887c310de456c167835b0a06094cab383b7071a531c8a791512a7648840098057023a00d404b8206853f07441e284110e96239437a89cf15e5081e0b487bb0efe081c11e896e83a3074414f800d155d0a7e00681d100fa124c065c00d0962032c22a8253182616c443887c310da3f2c5fd874b17e9094e1d3834d0e5e0a7c31986df05864afc9929231079a05f44aa825288ab0e5c22a84e110e21f0c4368f471789115647f8bd123222fea065c00d09620e9c39786e3255e1b7c4a48615126e115460984d905860d34918829f01964c9411b88e323c111561d392af0dc61b7c4a48615126e12c47bd845509b30d6c47f94ff1e5d12c61cb83a711f63e5c32b8c4f0b6221c443d87c3104621b4ad48bc489270d6c2498be127f216c450488710f8621b45ea866f096e12c4a058bc089630e9c39782c3069a0f34918829f0c664c9495f86df287603bc4a48237066e188c35b449386b60e9c47d849197aa3a64479429b8b22)))) (q (q (ReplayFast.packedGroup 6 0x58e17681eb03d2162c08781cf001a16cc437887110f6455c42c87c31046185c50e831303665544ab78035026602a418c88e10df22a0c1f48a7f080e1444285854f0f2e015c4c8816286330e4439683b92416111a189c00d03d206c2176c1e914610b962c589ed1e0227ea14dca75094e29c211bc3e911f107867518a9c836327f44f68aa113e1066e66194971a29056e1a18536821f07940f4815b0362043c0ad81e914820ac452a410f83d2056c0d8815b021e07a40cd800d14d24ef479c8aa7247a29e453b419b82b6043c0f48a2b001a29a442793bd154d056e0f481e102b6089c0cd415b83c2056c0418227a83e1f0c438822682b707840f4815b021d089e2a5884082b70e340ad941f0f8a1f0c404881f06920f741ae91a282b70034533858d02b507860f581e103d227c20f0c1e9025a07a408789f70b1a4ef44c0415b91ee4ef4535410f83d607a40ad810f001a2aa45348a8501920ee40e6c3491e5d06c60f58a8482b7043c0f489f8821f07a4087815b0316163c191819b801a265a0c5c1eb1511056e08781e902b630dc0068a1c82b700340ad87c310e203242d8415ba83e29b2096c9e9056227aa087c1e903d627c400681e913da06244fe80e38c3a05aa06fc6170f920f7a052c4a5081d01fe7e98b0280fb0d147414053857e0d143ca404f923e20cc2a4403d929a194200bc8710f860ac4a8b400d859e0034041803d00fa01fc167800d0106014c01e801709b6016c2c58007095621c443a87c322be20d415880a517be2ae449195150e560e6483d81b3038e2f545048653014e0fa425b8bd317ae479c20384a708b210c43cb9327009e132c0c540a583f60b3c0068083007a2794167800d0106014c01e805b095621c41a881cd142901fe01e82cf001a020c5b24053859e00f4006808300a601f60f881f329d9014e0298017059e01fc01e800d00b6162c04180070b6221bc8ab8fd5014a0ac448f8be080a70b3c00b807f007a003402d850301062ac414f8052807b00f403e82cf001a001c1e0801700b6162c2d894f710e205848af80df074a07c407182b1150e29bc487957081c728dc51c8a451fd6564a06fc2cf001a016c2c585b110e21f0c00383c129ee056c437944901c6037c073803d00fa005c26d810f07820b3c577954309be07140e3896d0f65043e1588970807b07ec167800d00b6162c2d8887122be001c1e0944901ce0e7400b81f300fa136c01e95930d9a043cab88aa2821f29144f488cf05e900f61e094f702c229ec01e88dd05e901f61678017021e07c4052807f001a001c1e084db00b6162c28194490b6253dc06f886f10e205848ad87c300fa0ac458f84612ade02b4245407d802e01fc03e410f802e0294167800d00b6001c08782b105de01fc537410f802e0b3c006805b05de01fc51b40a59cba005e167800d00b6162c0418017025a02940c2819b021e07c4a6b419b859e0034041805b0b16005c09680a503e606165608ab11f0a2b1a096c017059e00340418007014a04b40c281f115720ac45584185825a0294167800d010653b2096c2cf001a016c04180a5002e001c0f98351095621bc8ab91491f022b22052c2cf001a005c09681f1014a001c1e0944901ce06141588b34830b0b3c0068017025a07c400383c12892039c577412d859e003400380a50782512407380cb947e0ac454140a583f60b3c0068007002e07cc1e0944901ce27da01ec3c129ee05844f74017859e003402d858b0106001c00b84ab10e2457c01e80cb05620294087c22717bd032e5c992e9171900f6167800d00b6020c00b84ab10e21f0c01e8007074e032c43682b1014a12cc47d8bd481970b3c006805b095621bc8ab85030106001c8a48b9503f60b9200bc017059e003400383c100b6162ca2480e7014a10dc45c40a583f600f200bc0cb061602941cb82cf001a001c12483c1007a016ca2484ab29ee039c06f887102b61f0cab782b1015a07ec32b8de10e5a104437f801681970294167800d000e0f0401e805b289253dc0738161056207ec6ca40a5859e0034003803d00b6140c03e865703f60b8426c407d859e003402d8007078253dc0b0944901ce32e201ec1bf059e003402d858b010600f403e80a5072e284447b8a14814b0b3c006808305d901f601e82cf001a016c2c58007078201f4161834d014a12aca7b887102ae1f0caa882b10262066c1ce8c26814b12ac4388a4127d2291203ec3c1095653dc438816122be29ec9748a76807b0b3c006805b0106001c01e865700fa3f3c50b407d807a195c167800d000e0f3c167800d000e016c01e8657078206fcac6834b0e962a7201ec3a7037e0b3c006805b010600f4255886f10e2455c3e18fd5142e23eca8c403d859e0034003805b00670f04a2494f701ce058453a400d807a01f4006810f006607c40528ab10716032c563959715922afc2c688fd157a15ec2f084b7158612ac438887b22be208c8be873b2b521b343298ab705860d34918812c819707c403f8ab71e8e247c56440a580fa00cc0c280a5069a032c0f8803d001a2dec62781cd244506160d880cb021e00f400681e1071a08dc5e78185179508dea1f88211096313c2d841e180fa133c29c81b10196043c1c6803d001a0a6c1d9943f068e3d1c3d0881f104208dc235884b11a215542bd865317f62fc44e180eb115a) (q (ReplayFast.packedGroup 6 0x3174926885d020221ba087c5b110e21f0c09540a38b6a21c43e1810f01462b4ca0f8c68825304a44b540a38b6a21ec4118f130b6a21ec4118871011e028c557410f801a16d443887c3096e043c096cb11195204a4ab7410f8b6a21c43e1808f01f6043c095d53b0253029c0d48118821f0edc2c885b510de00345728b1d07160ac442e8c5d020305641a09429161d03ee0068b6881df2ae4a0f8bd881b7400ca9d40a38f8606cca0f896b2afa2e3418c8c0c813b05540dd8128811f07ac0f2808f0256028c1eb85a90e6207a408781b9001a02742c481771c9a133c2958181288a078c037835f294e040434680a10afa0a8204ec08f010602740f48a2b01b605b404e81e91456036c04780830b1616cc43d882310e21f0c00682e5066e1ac456b8f5f0045036e095809d014616a4398810f037215f41bd87671206036c18e87b50e8219a434986c71dc6554c0c78190811f079409580a3021e04b407c80fb0296023c0bb8e4d099e1fc40778b67005605cc7a640ef801a0d4a047c09d03d203bc051812d021e03e40b1812b001a28ac04788f902db213c75340ef814616a4096810f025603bc0bb84cf0a561fc421d80ef025604b408780a31c9a03ec07c814b001a0d4ca7840ef814604b408780f9001a04ac077808f82da023c19982871e9a05040b9c379201905b607d80f9029653c41f88287005605041a940ef81461a5c2d480eb013a058c00683af07ae03bc0d3950f1d4a09141bc832b054d03be2d581e9013a13040518a2b0b5203ac09680fb021e03e40a58163001a0ebc09583d70e6206e4a7881dd02da05043868707063e39841fc80ee82db162c2d9887b10460d04006814f01ae4d44752867d044a417c8288a39283a11547808ca6825b02740b1800d075e04ac05183d70b521cc40f4810f0b120644515817512be03ac37a92df04aa0a1c1f8816d0b5613042c5800d0b6621ec411812d15263c04531412da1fa101c0964163a77a028a095c1e929be04ac051810f05e21bd42a2809d03d200340b1816d859a23e42108ea682c70274095800d021e07a429c8a2b0b1616b4438915f145e213c60d8c4a8257028c779809d0b521cc408781b90afa0dec3b3890301b60c7433486291dc61b1a04ec1eb021e028c0f2871b01460f5c39881e9021e06e40068163029e0ebc0f784a1046e04ac04e825903210276006810f03d2028c14d8a2b0b160f5c2d48731037205d40b9816d019213440c993510e320274594822285370f5c39881b91de60966a439445064649f4308412b801a043c0518163046e0ebc1eb85a90e6204ac051800d021e07a40b181ef046e1284515858b0a8a23e478b85b110e221ec3e188230046029c308829b025a0f7c2538a7e846f07a405182f129bd02762bd81b902ea05cc0b680c90f1613bc04e41ef801a058c1d7814f03d2028c515858b07ae1cc408781b9046e1bd4168808303de0d140c894870b6621c43e182e50646071409883f318ee197c12c810129b60d0423c8a2e868b1bd42c580a30b521cc408781b902ae05cc0b680c9098616cc43788590a1d07be16880a3046e00340b183af03d20f5c2d48731021e06e47798545290e511493e832303de1842191d351294e4902168c0a3046e00340b183af021e0f5c2d4873105a204ae095819101f203ec0a592790af61404269831387ea277a095c1b902560e1412a83f5050d0b4600680a302c608dc34b83af07ae1cc40dc81ab05a209141bc8fdc85a307a40518a2b0b1616b400685a9021e3bcc437887b104646cc06e85450af61cc40dc812d09ce15c422c84f1080e288a11bc16303d2028c515858b021e15ec2d487310372003418e8e7b046e1a4c34786a905ca0fa40d9841b1f4616b487e911f10e2141440b84590ae213441f985e6846f028c73d867f063a07a4087800d1de616b406e82f110de511435086a9236649f48f3820508b2414424e8a3e82c7028c087866f120504b65418a6707be29d2064c57b0f1215c2051c1eb05a2043c0b181e914560794051800d029e169c0bb92a70dea03240968ea7059a0ee4aa688bb22ae457c39d83e1094a28f453289f503661f4416b8536825b0b44087816303d228ac0f280a30b4e05dc95386f50192567c20c8a808147043c2be816303d228ac29c84cf0b4e05dc29592a70c5e1bd40f282d10192163c00680a3252a4a4411b83b107a6513416687530a023eec0968b171175028e2d38177254e06e429c84cf0a5615f439785230c5e1fc403780a308ca178c1f88715028200aa168c10f03d2058c51585a702ee4a9c37a80c90cca4a541d88410846f05dc94a83b1081d03260f48a4703ca27f411b8d0b01920c8a11bc10f03d2058c5158539099e07ac544800d14da0d2411b929107d21fc211bc0c903d607944fe8a8920c629f20b1c1e502c608dc16881e9147a129451f42d18626058c168886d05db1f0c49d42d183d2289211bc1eb046e07a40068a4705da0b44654423783d608da19bc58b1e022a6a11bc58b046e0c4a191cfe5153908de0d9816303d2003411b85b310e221ec3e188230d6221b4aa8956f06322a7211bca6514c202c4a01953a82c707a40b18237148d0bb65508a38846f07a411b81eb147108de0068aa11469058e0f582ed02c608dc0f4810f15422a0c25383e914fd0c4e0f58312846f07a4087800d046d) (ReplayFast.packedGroup 6 0x1644170834b139a16cc7a984a906be34921a5c2f506961b14697434b8306129c9b98d3485eb348c6fe91591bed09861a5817702c705648ac8b14825f04ac04b800d02c604a40a7869707aa50440978091097a036606c8118825f136c0948371011e098417a83b70b221a5c1ea941101f616cc250812f0f86207cac042f5876e164400682f5073a16cc7a984a91ad10e76006886f10e2456c3e1914f10da143465942f59aea263417a4261801a09841cc8f911ea621c43e1915f10da1ce45c9439997c6270c5fc832324010dc6094808f001a07bc2c8822506e10e165a69597169d0d165588abd157e23f45634261868a2ad212cc1812a761f0c40f8871046e09647a9816b180909667e59580846f2ecc7a98bb483032ad455e8ac904c22afa0b1c12b02c6060412c823684c3401c0b54237801a08dc1c683b70b22531c2d88f2f29ee21bc43880570f8654ec43682611aee1d2c11e4181825606040b14371801a2b945898b1511fa2c6a0b1c08f05a2058a191c4a906450d165c08bb30c1a2ef2168cf7b001a16c4438887b0f86208c15382d106310c8e2538bf0863305ac5ca42d18f8654ec8a881b310da0c645fd42a7970221b45d94163811e00340b18ab48257025c00684b705a224340a7812b07d20c7c153825906450cae4988d2a8647023c170c159001a531c158843c854f00341a2822502b2060c58a412b801a025c25b82d1121a053c04780b905c21644153822502550b8625b80b9121a07bc09787c3103e21c42d882d38b1a322c1ef8bb483df2ad456386d5109e29e40f742d185a20c8c16982e106550d7e1588cd2865716440478f4f06550d760ac859103990cae0e6815885a70c8c168809707d20d2c19582d316010cae195834a85a705641698b0486972be41588b0c868b2bac1588b0086574564403432385a20c7e04794c8863b0c347f7831d063e25cc5bf431f85a60ac45d0431d973a0ac45c3430d801a06445c042e585622aca168c4b7012e02e41688591054e025c0c082d085a7129c9b942d1817212dc0478f7b05420a9ea02812fa2a254ec09880a70232021c046819300560504269812f06e20de497142a1811e2afc0478ac9001a2ad49b984a707d22aea0afc0e502be075214dc8c710d903260de80c8850f0d2443141ef9586393455b40db8f86036a0d6d05f266204620c1c3c101ce129c77c417fa4223d4c68a41239ea617446eb410f9ab63d4c6ae40ef92ce346a04bc0ef18d203bc09685910b6221c43e1800d02fe043c599812301de05fc006812d0b2216c443887c3021e2ccc8af896910de455c8ad80970252060c1e2936b082222040ab86f50e5a21c441b886f036a2cd422d84a50b262ce429792a908de024425e900282ff03bc09685910b6221c43e1800d15a6507c654956f014e003425b87f301de32a409685910b6221c43e18097023206b40488f27094e3572096c08f001a07bc55c412395fe054459a410f821e04b2077c09701de0604091817f04b30e341124245930e48420bfc00d02fe32d4122815922b232b2122c00d02fe08de65a838d076e16440068f2f0b620d044378c5d2852329a0bfc08f001a05fc21e94c68247060411b812282b70e3415f815a846f0e341db8591036a003479794f70b620d040ab886f10e21f0c0e281c702620b4c16c8261035e204c9988f24824706040068c4d001a0e342c885b10562048c43881590f86457c7cc873b18a604a46284225876e164472c4191856205620c0c5910b6204ac07dc3b7139903be04780ef032203ea077c181011e2af40068ab502c603bc111cf53157d076e04890032add060604780a3030205ca051c08f01f5025e047800d0146025c0ed81ef0b22061e2d888710f86061a0f7cbaf03c7089c5ec41db812e2b4a0c3c10f198e04b6a0f8ca8821f21b4aa88dcf0276356a080d29d163d025e051810f0b220edc2d8887b104656042c885b110e2457ca63808f001a025c080812d087a05fe006828902520cb4659412d871a16c4438915f0f860ac44368f9902b21cec0948d74820300345898ae510aa0ac458d812902b1025e2c885b110e21f0ca6383b729ee015c43781b5001a04041c68f2f038a071c170811d006a076c04b812d12c232ac65a8cad0efe1cb4451845b0f76164c0c3412d90da048c6bb410f811e03ec0c880a3011e03ec096800d157a03bc2da84ab0952043a077cab110e2005c8af8ab31cf203bc0bf412d811e058c1138e9717e616c443d87cb10da2e32094ce7901df0dac18640a3811e003405180ef096e3a642d8886f10e2456c3e1915f1e6e04b409484b7166e2cd49dd9211167a2bfc0eec66f0ece1a5c35c40ef81de05dc05180ef011e06060c08191832216c42c6822717f9064643887c3283e2dd20c0c4b7001a2ac455f858d0b6221c443d915f104605fc1ef82b10cde0dec3b38867156e2acc35e85fb1349043e561853f157503be0778591096e043c095c00d159d03be047800d156a12dc5da858d021d028e047800d014604ac9fc85b110de21c48ad91570f863c840c080ef27b623342478b35283e37620c0d15722b600345d793db119a123c6ae412b81461284095817302ef0edc2c889c482e7023c0b1816d06924dd20b6c2271819058e1c4808f1592163c1dc8e588257023c07d8591021e04061db8591001a2b9458e85b10716))) (q (ReplayFast.packedGroup 6 0xa9c8d5823681b312dc337876706f623ec4338367280e042c72440a3863e12dc06d8017011e003407880f501461a5c06c815b17022e2c5c982271d66213c5c68131171e3ce4089415b896e1a5c06c81b3011e05bc0c2881f10421f0c8af884b283e214c0c083e90766056c60188ad17d9061625b869701b205bc047800d05a60f7c0c292230303457c0c08739179d061691187c3283e10bc605416f871a023c0068bb5177a163447b8bb707d22ec425388ad10e21f0c8af953b0a9a09b4102416d811e003418c8b808147023c7bd80f501e2028c30e808f02da05bc0c0c141051905be47f9580828305bc0a0416d811e05ac0b640db81b6005c0c0859101ba0edc0ec915b10de207400681851ea6560458a4185801a5604589418181b6023c5588abd0302088c55e800d156a2afc2c68f53068a21ec13a88231f39060606d808f001a060206dc08f23da005c06d80dd0b220edc0ec915b103a0034ac08ace82e72cb49dd8b2681b7023c15e808f1562036c17284b7011e003434b80d903de061206dc08f001a2ad4150817281b319bc3b386b8802f023c2d580170401025e78e87f928065462023c0b1146d007e3e087c304ce1a1a00bc017008e036c04b81cd01b2007c1ce81c30252066c1488cc283371cac006860d06e239340cd439d801a033c465845d06e235746ed831b1b290dc61b88f5309e90dc6437887122b61f0c908886d1a290d7e6ad82bf82a20562148c1511935066e0da8d5b1a2a364c1e09211057e066c3e741299baa054468f401f81b2073400b8591008e036c0068129029e070c00f8871050f457c1438ca90e72333200fc10f0b663d4c2508dbf1baa024439c81191166029c00f42878f86457c4368d5b0e72375210dc591001a0a1c6ae821b1bbd0a1e26d83e904c20a1c0d6c1ad1a2648443e68738835b16440d6428792e20562130cddf1a3e060c6e440d9812e011c25b890d039a005c2c880db001a0fa406c8ca9198a333466081ad8daa2bf206cc097008e12dc1f4890d039a005c2c880db01b206b410dc78d0e71076e42786d51b8a3cb429c84cf0b4a04c48b49279262506b606d80170b22073425b8097008e24341f480d9001a053c6ae8d59081a22b206ccddf04c23722056c8eb1e01005e04780db15722e1402380971d322f5c06c80ad002d03660478bd71d322e140948bdf0c1a2f54056c4b707d206b42538bd2808f036c0478047015a0d7400b829101b2076c68b8dcd22ba3bea0edd1590536345206ccaff1666241c59a4017970a2e6c5ea8bd7002e3d4a056c287043606d4023808f01b64fe404b84db001a0d7439683c501b202b44b18cc319523d4c252845b07261d2c43788711df2103c424915b0f86039407086f726d6071409284cc81b3086c06d804706ba023c9fc8dcd1df61f043e1915710e24f6c0e885b30cfe0f342508dbf2822024406c40ad872e0f1439681b503b616cc77c840f11aa21bc43880e501c212548ad916d0f86504c9b5956f0d7e141c09280ad1001070e0e18dcc83b712841338dbf0f82076a1aec9851bae231c6f042878436011c04780db27f2025c5998b3f166a0f1439681b509b63d4c252845b10de3be4207884922b6455c07286bf26d6141c09288150f764a740b4421b808e023c06d8ab9025f12445c24047811e036c04b804701d204bc1f484b7011e4fe42d5822b01de14e42678291072e031414386530cde1ddc1ae821b1bbd0d762539120818b031468942919936456466242878b6221bc43887a70f863b7c7b64261894e06b2077c22b078a16c4437915b22ae4e54077422b9a42372c0c18de0825f023c04b80db008e03a41158afe81d32f845cd8bd70b7a0fa45e9404781b6025c09781cd008e333c66283c509b214e41f48cc1094e03a4208956702ae1bd47dc8c96808f12dc04793f9001a09840d6804707d208341e282871356377c3a5893f026d0a1e25382671b9222a439c4047896e19bc1f4820d078a011c3a593a1281653dc2088ddb0cfe36540ab86f50fdd011e1e283970af6129c3a58dc50a72133c13387c12ade071405381310232121c7b693130326117c9ff80470a55099e8ad91570ba109866b38d5d078a1d2c6b0853907d2356425380e92742502c208944902ae19fc24b8d4b0dea242487e420d9b96129c6f041ad801a16cc43887c32ade029c13381ac839b036c569412f812e023c06d800d15722ebc5c28be117ae04bc5ef83e90e722f4c459884b115904be5eb84b70cde04ac5ed84ab10de21c48ab87c3104a55bc33f80a705521adc9798118825719bc29c83e917a622b425388712026446206dc12b025e098410680db076e16440e6829081b70a1c1ae8cd70306484466887cf012212f406d435d85620a1e1db835c841b0984106812f0256025c81e8591050e05444034287801a01fc57185b327ea21ec58588231196316a130c12f0256023c1308287011e003417083b505622e045c589cd1ea50b865bf829b17410a1e047812b025e0d2a130cab1157a088e559801704450836097812b05c202440478f4f041a09841c6835f050e0a46006815902a20a421afc35f071a023c7a7828686bf00340ac82b1195509860068260841b3d3c006830d041a0d2c12c89cd01623d4c5c5434b8b5e2e7a106cabd041a2aca18ecb7f172a23d45c542e1825e023c7a7812b063a) (q (ReplayFast.packedGroup 6 0x431a074c1fb002d02b603682428147164461985b080fb0a5c99440538276014c608807d1795014e09d805305b62f3a00bc01701d101ae30086ec802f028c03580ad002e04bc07d812a825f01ac00b80d4814701ac00b80a3147904ae7a98a3e81ab003451a40ad802e023c0358a00802f005c035800d025e287200bc06b002e023c00680d5140a2854056834905621b545018a131e72281a06ac06b01aa005c047800d140a04ac158816b14063e5c50b412b9042212c7a98a0e8153163c05440d580d6057c051800d025e299200bc017056a0354095838b002e00340bf83b703e206045358947095506062c58e5882ff0354047800d00d6281407ac84f142903be1da8ba881ab03d40778017001a07c451580d5025e0bbc4658a5e81ab03d400b81f1028e03bc051808f29ae0eb406a412b8146023c006817f030204ac5fa418182fe028c047800d209201ac5328931153505fe00b80a303e2538c07a801703e2028c0a383ad01de023c06a416f857e35fa0afc0a3011e01ac506414f9b1223dc6c1412b92ca387a07ac0a3025603d4006814f025e164400685b110e2457c60d414f876e16441c585b110ba21c48af83491aea08bc6b7412b81ea04ac0c8812f876e16441c58e588257005c1d680ef001a11c207ac017056a00340478017014603bc2c585b110e221ec8af882301ea2dec047800d0b0a0eb40f88a0507be535c8048a0681df00340358a2b01de023c2058a16821f2fe42528c0281eb21547fd86db176503c64278a868147028c074c06b1441028e051806b011e28042c883b70b6200344e68a34814703a4051859100d6005c2d883b7036a0e2c006886f10e221ec078915f10461cac2a68ffb285e098c40982d5143903c61db800d10f6208cac0890514d503a6051806b002e0034078814701ea14e41f48895076e0e2c437887b118a456c8ab8823229e50bc15880e902ae0d0444c81af25521d3c4408a4a81eb01ac0518a2b001a03ba078c0a3071601ac00680f10a0603d444a887b10464b3ca1740f5801a22541db838b10de21cc43d88c5104603a407a816b14d103d62c883b722b607648ab87bd092a55340da838b0e5a45b407080e5285e453c42484c9098e05a43dd877f08a608540b5823d0e421c8c13185f681e328ac077c819095621ec4119157076e560c074d58114d9038e44484aa81b3213c5db40ad942a565c50b40a380d6028c05640cfa6122ef2056c08f001a28145078a150e0200a41f48a0a814700340478017075a23ec03580a281530ee442e40a39ef628140718a1680d707c400b40239d3223dc6af40178046028c0478e99015a005c06e800d025e02a403581c3050e1f3c438817f01831f3c43881d9021e3d4c1de8dd51b26213c79c8dd080d702a404780a3015a008c097806b1d32005c06e80cf11961174a2485b1077a21c488b8d928153023c05180ad004604bc00b80dd2a620d72035c0230146023c74c80ad001a061a011c08f0b56080407480a3011e3a64056801701b201ac10d800d002e028c056808f1d3203a406c806b029e12dc06e80f501820fa4011806f8b624624438402380de003400b80a3015a023c74c80e901b201ac4db8ddf199a037425b814f01ea03c42c18dc92892075443884a7077a1f0c6ce8023038a3ce40a08035015204746f6841d0056057c203808d104e4092060c57b1aba35941f48d59094e22b477c8871077a457c6a5873b02820d8a037c017014603a406e806f02b65122037c00d002e028c0478e9901d20364035814f096e037407a95310af637d41f4820d025616cc0a088711efe0302035c4b701ba0fa4486816f107e03d4035806f045603bc43b8539112d05be0a09531025708345278d9e81b303a4051808f1d3202b40d9801701ba003406c814f025605bc0c08cc71bce376468c872b07824844124915b0faa0b5c1b2412b801a028c056801701ba053ca988113108e04ac096946722fa22a4427915b1bc6076479c83bd1b2d04b61138de6825702b4051800d19520c446b241139bea37a4a338d6681b30374006812b01b2056c0ec87cf0f863c8408991591e661d92095c4b7001a54c40ee812b044e37a2095d5311acd03a6051808f1d3202b400b800d175e2e145048bd7025a12dc0748bdf07d22f4c25385b310e21f0c8af8c8f040903a625b8bd701b20fa45f080e917a603d4253883f025642ac0a08bdb0e2e44020c0d41f28ce1f0468f915b1e8105be2c8815927f63d020b6cbaf17b2519c5ef415b878a0f04690411382b2507c68c40ad815a023c8f640ad811e028c55c859115d2005c06e80ad1666044c0ad8b35094a054477c8aff077a09d458f415b967a23f40e1411381462cfc04780a315720f140568b33002e037459a84a51df102b6051800d002e044c59f80d9167a023c55c8591162202b4051800d002e044c59f80d907d2244a06cc4b7121a0362089c08f01462ae400b80dd2a61028e04785ab0402005c05180db81ba531a051c0db011e028c089830d02b62e245bf83b502da089c83b8b8d1726232c067829e82db023c18e415b811e036c051811306960ac41704113811e044c0ad8b8917163d4c43d882307be05b45c182751e722e4c4278b8e82b7023c089815b02de2dc43068b7a82df3e5c13a8c4f02de0ecc1a18f2e82df2f1414d8bc682b7023c1684113801a) (ReplayFast.packedGroup 6 0xa24a9d943f065a029c6de8fed1b1d077660b8f71177d073603a801703d255b42d8815f10de455c8ad8289281607347c38881078a560c95483011382268c6dc87270ffa14e444c41cdaada16c4437915710e2005c19181cd17be3dc45d741cd9caa567cacb8c110dea2ef44e7864482bf21ec411887122be21bc0f4807522ee057c6fa8f13182d057e00b81e902d6057c7c38bde8313271c7c780a72a7607440c4940b1022375a0c4c8111b25058e25b867302c5042e08581e92ada05640c48b7d030632120c4c5b110de455c0ac85bd2292016c3448bb482c70bf4ad6410b802e0b3c316807503d2042c0fd956d0b6221c443d915f104645dc0b1826117bd042e0f4801700ea19c40fd81892ada16c4437887b22ae208c0b1810a8313005cab68393095216cc43887c3038e029c0bbd1d30501058e7a7958082bf05ac4e0410ba0c2375a03ac1f100e902661da80a880eb005c0f481fb00ea026455c8b350b2216c4437887122b6457c9088aff049e3b5c73c8b1102161ce44e38b3c815356048b28738813301d40f48017015212f40808099049e3b5c73c80dd298e2afc56381ef0b1a0e3c47b8ac082030eac338837b0ece07dc3a286b90d7a15542fd8693126e179c9e786c106e61d82054c1e900ea005c04c8ed7049e39e408589c701b6057c55d4099813202a41db944901ce2b6206ac3ab0ce21d9c3a286bd0d7217ec5a940a982ee056204cc1e9155d01d60fd81e9002e062403a8b35167e2ae48ac8aff2652455c7c3810080eb2b8400b81e9039a02a404c80d5049e0edc25e80910e96058c1d1895d01d24dfc0ee82050a7e4d0c7cf8119016e24d44d988af047201d44da82350e2a254c201944d09a215549d5420596a211342528f8f127a103a0b1d597076e2c5458d820d1f1e12947438b0e81ab0edc05481e90422081406a816281332b2455a83b90e96565c02d8ac3158e05fc62080991fe502a61a48389031207a498380a91591073600b8215039a08340bf8384841b093c14981dc839b07a4233820d039a2d1a106c467002e07a4106821509c2502c4378f87039a2c8210ac1e9041a0edc10882050a06016c0b1834907120edc0c4885c84230edc40e886f2b02058c255805a840b456c8ab82050f023d92106c011002e2aec55f8ac9094e16d49b9886f22ae3f1494e820d156507761c28f8f0b8d07360e68ae10952062400b81dd157e17a42d68211164907762548017031207744e380a70b5a21c441b881084233e1c43741dd895206242d6886f0022005c2f481dd041a3e1cacb9572841b2adc55a8209869a39d20eec02915bd0756338822c839b07740e68b03169e16f45a441cd83ba075410481cd03f62cfa0e6c1fb039908260fd8afe83ab077425481d502b24dcc5864205961a4e5458341dd96022d0c55d81511681075656c8183155d07362de8b3482ff19cc061817f018e4d1a0b1c1e9156a058c58e41c3880a54920cdc73107aa03a479a855d1f3e194c33b87510002459a064c0c9051906461e69234830f166c21f41858ece46fa0bfc62d0fe5056e1db815a81d302fc5aa40d58a06082204fc5910de1025e0dd8210811f056467f406f84ba01ba02dc2cf00b5001e167800680bb156446d4017801a01bc00b808f03e601740748097148a28042c8817f146a45dc459879310963cfc7b1409780de03a404f8a3c80bb01742be801701aa17cc0748a2b002e0e8402e857d01aa1dac8d889010dba025c037818511962514349863b030e128435d41878b2216cc437915b1c7e30720c2c0e9002e0e8402e857d01aa1dac8d889010dba0f2c04f85ab09822514349875f0c461aea06ac097002e0e84037809f01d2291c3b98a3f147a45647a98a3310de094c1a793d8813f027c074805d00de0fa451d409f81d205fc02e857b011e01bc06a809f1456133c29c81850b2216c4438846b148906160068b81172600a45c540d5895621c48af80e900de027c522873901a904de9d88136813f563400b406f82fe03a40378185013d01be02e83e9012e017400b800d01d205fc037859114c6061c549860d22ee1b544278a8b115222cc7968a2b109604c429c84cf0b664c4c1f98a8d0dda099c2f18a950ede341a0c3c7732b1a15f49f18a8b0ca62324546406f812e05fc074805d002e00340c3806f0ede18342c883970b6221c48af91770e76299453383010ca6060c1de815914be0fcc72589a480df16440378a6d078a0c020c3c0e9145e061604b817f01d2005cac689ad1449015602a843282ff03a400b81f313cd04ee33f8230812f03a404789fe80bb017404b80e91481025e00b81f301d2025c02e80d50b2216c443887c3283e27a2095c3930275025e02e808f002e07ec500405d802e07cc006808f002e03a404b8a1114d205fcac68aa70e72213c4548a2b22b604ac4e5892f00b905fe2c88a990f8621c43cf85b28257164445488b322b6455c42588cd27b616cc2478a9e812f005c0f98097001a03a4047817f02564eec4598793030a1644a0f8980830b4eec4598793105504ae5028591025505fe535822713f504ae7c28a6a812f005c0f9809701d204ac1c8813b13cd025e074808f002e563404b412b802e5634047800d0255057e5638ab500522afa09dc13b014504ae09589ec825f560c536412b940a26b453240fb81f609acad840fb8f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba04cc0b7017e39345ec8099181502fe5ed8099182102de5d28e4d174502a600b801f000e12f408080a8815f036460540a980ea07a4255884f01de2f7a037cb9b17422e7c0778f5280530e4c0c0401f83f600a400f806f02b6005c057815900ea02a4180944901ce38ba054c1590e96565c8ac805b1afd01be00f802902b601d4003801701220b3c02a862d00de02a46908dd702a23782054c0a922b226ac09b8dde815325d409b8d1e803f007c0148017015202be037805b0c5a0622054c01f02b200a40ad80a900b61d2ca2480e7190902a60038029003e056403a84bd012202a405380db023102a6a9d87c122ba456c6c0401f80ea001c048802902b60154113806f003e1d9468c401f802e001c167862d0b2201d40e7857d1eae02a405380bf016e25ac3e087c322b6455c43885b3003e048c6f0401f8f82455c2c8801f1bb6074432781410dea26d401540a98ce20eac25e809105060a0408c8251020e00649a9406f82b61d2ca248d2101ce378202ac3491105013e5de9597177d00a60fd802903d2013c0ac8be1175e0f0c3a5805a809f005c01481e91e9e013c02d874b16f9013e0ac81e9176a2efc31688f5176500a616780170c5a00a40f48be117362f545eb83c3132900a603a8393069207a4ab68f4f10b9001e0038017005207a405783d5049e0a2403a806f03f63b5c73c805501ba275402780a91ab20cb46b640a98b22005c02a8393044e02a46e48dc11b8645dc0ed915f018102a62c883b72339013e5e98bb117da02a442783b317d23ce45e14029815e07ec014859100ea001c027810b026605641e081430a06059c6b68d4d1ab20e6c910866329b24ca40b1c563103d050e0ac83c106023724707918d1b4904ce03a8007005207ec0278133126206b46e04133800e31d2085c10b02b20f0418083c11e863812085c393044e042c1e081331b92370c4278e4d1b8904ce49881811c163934707410b8656344a027c0af002e07ec014859100ea001c2d583ab0ece07dc3a4857d021604cc1138159009e0f046a68f2f1ab104ce6ff8d2702a237e2085c76703ee15f42aa8ecf06f619c41d586570de6096c63b85fb100500a60fd8017000e01d4014810b03d205645d88bd317da016c1da865d0955042e014800703d22f4c5ce809917d900a600380af00ea005c2d590f503ee2e742be8be7044e013c5d8400783f600a4057800700ea16442d8887122be21bc8d9915b002e093c76b8e7900aa0374a6381d9077a042c8bb8d5d1a963ce40bf8d6104be356a085c24f1cf203746ef8d9d1e7205fc6f6825f1ba902ee5ef880b179d00a60578017000e07a4127807503f63b5c73c80dd00522ebc5da88ad10de21ec8d98823287e2eb479c817f1772097c5d94029815e07ec00381e9017600a436a8bd7109e29e46438bfe817701d41c98017015e001c76b8055049e39e406e81fb03d22f7c60183490b1a22b442e886f076646cc5e78f3902fe304412f839880ab0eac3388767193a0612003c1fb000d013e32b804e800f02bc03a80170b5607a402a80bb059e016c003804f02660bbc0c183c1021504ce03a858b002e2dec5b680d5876a0992027c67106f61d9c767804f126e035411f86931ecd02ee02a80af03d201d409980bb0286058c0ac8d4b1aca0eec18041638b2216c4438915f02c502ee05781e90266015405d8bdf175e00a45eb40bb80ea07340ac8bad177a2ed41dd83470175073607788ad1806224c83b4133802e01d41d586710ece07dc76787490aaa15f412d80a7026616442d888710f8654ec4b5818986be3572099c1bf064616d443887c32a763cda02ac0af03d2005c03a805500b6001c32b834d095621c47b48b7b0306320a02ac0af03d2005c03a8133031218b402a4189802e02bc09980750b2216c4438915f028606240ac8d6507820c020c4c07502c745dc130414380ea16442d8887b10460e34a1783b70692056418081831afd015602a8bdf175e05b44278e4d17b5015602a84a91eaa2ecc0548bf880ab0e340d985b510e221d443d87c322be20d44119151038e00d40778159123a2ecc5de80cf076a02ac395907b25062edc1ee84691c9a1c945dc80550b16132c99340ef90f6208c438915f22ee03bcac041338ece232c42d407d8b1e01f2085c3011b5d02be0fd80ae818b50047d940af821602bc0f4828900ea01bc06281331b962fbc7098931065904ce099858f2812050a0afc39b07ed050e6d295971b2104ce00b81e90266163c7c39328818b042c00b80af03d2093c03a89c71f1e0a4c053956d018a372c5f78da7076e2a3a062c441018a050c4c786fb1b7e103a0a1cd911b42007ca9d40c597a624e45e140af83f6042c03a80c503d202bc6e58bef1c263d3c498830082672f4cacb8bec815f07a42d580c50eee042c03a8017015e19cc06384b70dce058c22f91e6818b042c0f480c51b962fbc69688e71c0d031608581e9002e01d405780c30dce050c17d40afa336057c06282f50e96016c0578159120e35a2057c98f0e960e342c7872d03660d240b5923f0a36198ca67881d015602bc099805725ce45b44c8415f97a62f945ce88f517c5042e0fd8017021605fc00b810b03d255b403a85b110de21c48ab87c3106e062403a801703d255b42d8815f10f6208c43887c3002201bc0e681dd03de359c7b88df483df) (q (ReplayFast.packedGroup 6 0xd1c8af8ffb0d9a287cac98a2880ff013c00680031ec2008c0ac807f010a0d8450a4085809e003400280030b5630ea03fc04f0006195c50a8a9b02a22a8a019c04f001a001400185ab23f600ca03ad4e1141100ce027800d000a000c7b0858b059a16cc437915b0065013e01180031439008e011804f0afa0212027c003002a013c05180a100ea008c9de80170ece0e240e0879f0132089c03f404f802a028c0508075004616d443d88232b020ed49de804e8147008c0518005002e0eac47d82cc8147028416780050b6a21c43e180548143079403ac003002e008c1568074810b07dc00b4075800a47b2037c00b002d01567728a8480673c6450440238006005c0058a2b109e005c01980550006002c17886f51456008c1c484ab030221cc1d9878f271201bc0018ea70b5229ec19b8aa7154605d4a28814108b6277c06e8797080e0fc4549406f806601540118003001628ac25582f10dea21cc3c79389071206041d985a914f62a9c0ba814106250156001800b1456008c1c4809914b500ce0118003001628ac1c48181076e03d2011c00500062a1a00acf61002d00160f98023002a000c3b78005002d008e0068351202100560f5801512f6005a00ac003006605643b7801700463d8450283c1002a27b2019c0030ede005c011800b145603d40198054800b008c002405b8fea296a002c00b0009015618d8a4a809f29548b789ea80470e7c1e3401386d255aa003c9410d7100161e5877307423a143388ecf0aaa327487d400383f6004c02a8003002e013c01180050b22093c00380910d2e12f473c8e7f01ba02a42a2853f2892157c1aa83bd11ee365a009c0550046005c0018075000a004c2c88007097a016c42385b110e2457c941812d1ac901560378075000e0244002801700060edc441834700aa013c0118ed70d2e12f400a8e7f1aa614fc054406f80ea001c0488005002e000c1db8883068216444768084809f013c0118075000a005c001824f000e01bc05083a326fe02940e880a31bea03146eb40a3878a1d2c94e80a2814b22ec4609401109637547a98dde814716446ce8d931b320bdc29f89108143008c027806f002e001c25e80050b2201d4048862d0142356c4c48d4b1aba35946b386fb094a12140af40a18b2202841e280c122ee36746ea8ddf0df60292050cdf51b3e45dc1de80c080df01d4002800701220edc441834718c2565c631404f804601d400280170006093c0038091079a004c027806f097a016a037c07d0225016e1e6824f0122050402d80b2809f0154629959718a1008e03780170006093c1498212800b07ec00281e916d900160118017000607a403a838d0146001402780a107460bac00980ad287e207ca00810f017502b65e48bcf178e199c5e2404f800a01d40118017000607a402783a3015a004e1d1824f069a39d40128c711cbd001603a8023002e000c0f4824f052602bc002819b046e004c5d640af80ea005c00181e91f1e23fc4e394ff11d1028e0118017000607a4003807500de02bc0518ed7175a0fa4a1f9209046d028e0578075002e07a472680a317722ef4255887105f65202057c075002e07a402783a3014602b6056943f17a2565c5e740ad903a207c8ab940103ba4a745e740a381d205041a68f9f1cbe39d2011c1e900ea0b3c01180a302da07a40118bd700ea028c5ef91771166212c00383e91ea62f52051c02303d201d40f1806f802e000c12781d480a74fac34c89248047000c00b806f004601d411382cf03d2093c00380910d2e12f473c8e7f014602a42a2853f015e014a054c24f015a39e2051cf3900b602bc603406f804601d411382cf03d201bc05480a2816704641528235126902a603a8017000607a40038091037e12f4316825900b6400a051c39311fe41dc60b8f47179d01be60695971815016e0a083f11f3d008e00b800701520b3c00b8003049e0a4c03a81e9037e271c0538258803f0e4c438946310f5000e0fd8002802b0bbc1808d56800701d4001806f02b2005c0f4801f000e024425e8101002a016c0518d5d1aca0d7c1cd83e90045028e02d8017000e12f400f810100de056400183c10b2201d4048838d11060d041a380b3016e053c29f80a2816f0fa46b88e4d1a9d02ce02d859102b205440b78d7b1aa223dc7268d78802b0f0403a84ab0602512443880dd01ce1f0c08c953d1bbd000e0fd81e916da02cc003801f00de05640f48075071a000c00a805b01432ed45de897f176d005603a838d002e07a42c584ab10e2457c00a80d516f5005606780ae800701d41c681e907d2000c02d8bb9046e393443d895b1759000e00b8159076a12f40f4809100ea140c2c584ab1e5e21c41a087c32a76454405381312af2046400a82710006028463e8b688167001c00f8017015312f408040a3814602cca7b406f800e007c0378075044e1644048801703f612f4080805501520f0405b83e9017e45dc060c8a91166456c3c981d9201625aa05fc1291bbd02de6f389331bb102a603a809100aa089c05483e91a3e345c05f8d1480ab0edc02a40a99a3224c469e406f83f601ba029c053180d02661da818080df02a400b801f000e12f4080807503d2089c04c806f016e0fa45ec8bc91dee302a05bc0b717be2f5c5ea80bf8cb245da05bc3b501de41dc6018f5317f101be03a8ba307d2) (ReplayFast.packedGroup 6 0x3be0018cec81d7000c70140e3800637ea06fc0031ad5036e0018d2881b3000c66a40d5878a16742a988bb0f9e193c0eb86f520e5033e37786ca819b0ee491f40c58eda484a060c8c10faa22fc3c8859b01ce1a1430481c3093d02fe00181fd1be102ee39987350bcd02de00180a5167607a40018d1d17ba000c6ee8d6301ee24cc6f840a9892a2122052c003014a07f407b8d8716b638e41a480a8814b07f40f480a48167000c75e9076814b000c07b80a5015e02cc00180f7192102ce001834922ee22d4411922116f102be0018adc815b000c7839076814b000c5dd8d8b16320edc2cb80a4815345dc45a8823244207a460740a580de028ea6c80a1876e0e34910866302c6207204cc00303fa03da04bc5611ca1021676986cd10ca1fdc899408380062a42040c47d239901fe00186ef1c6644f203ec0030dde072203ac309212101be001867518d501560018dc7069235aa021c04319121b5462640438da61b5c6284041879a08d497b9230806707d4014c0031459008e2cb83470545005e2128080802b1be446f400d800647c2005c7711dd500167168003802a00cc00b800d0746093c00180230b1600a40dc83d31d5a25740668949232e0aac0368f1b01f2194c3388005001601040538f772a763a9ca014041849e0e8c1978e4e801700cc00189e6800b001400b8029002a0034066824f00060f4c00580430046162c02082cd0b6621bc8ab861714dd001601980170052005400680cd049e000c1e981b907463ab44ae894905563c6c33886530046162c0028d0b0b6621c48af80550a9a01ba02ac017002a0034001800500822a22021c3a31c8e05d41a694311eb24712014c0170006003400a80410051007e1ab83830411005e0018015002e008c021807d1c4e01d40f58055003e12c45de407d80ea008c00f840b14c101d600f800514d9010e00f803313d9007e001801f0086005400280170046002c1278075095621bc8ab807d00fe0f2402a8297010501fe011884f004612ac437915700fa185c43d882302d6367203ec075004612ac437915722b6005c005800500fa01546de8e3f010501f601184ab10f6208c42780051bea0f7c6de40758046162c00a8017049e00cc03a807d079216c44379157052e185c0f58ab680fb01d40118033109e2cf406f8b2c80eb008c2c58033000a2cbc2d8886f10f6456c4118e3f07be467a02ac0151ec20e7c48d84aa8087010c00a83cd003e005c011824f073e07ac02a84ab10e25004037807d142901be0028aac80ab008c427803313f5010e021801f00462a840784043803e008c002884f1559007e00a80170046010c00b801f1d26008c01980050361010e25588710f8625ac05389c6805300cc8f6401f80de010c515858b0b6221c43e1802900aa0ee403a807f003e322203ac03315b6038c56f4055802a010c019806f1456162c2d888710f8600a400b824f10de455c30b915f000a01541e48075073e05cc14b9401010707ac10340558066015203ac7c3005200cc00a834f285207ac13c4029806600140148b62808701d40118aa100ea00cc2c785b110e21f0c04180750b1e16c4011886f22ae005c00a83cd049e025c4e38c41008604ec412408380aa005400b824f0b1e16c443783c9052e07ac3ec407580660214011404fa2d629ba019c0030066013c0f9802303ca01d437c8ed10e9501d600a801703ca093c1d48023036e00145368aad1512020c0a2889d06fa0094764404f83e600cc0f2802301ea12c40274033800601d40f983ad0e5e06dc00a80170046093c0f28083006621bc2704033802a00148ad9157006642f40978a04810700540028a6d142e3eac1778a7c80eb0b3c1d68585002a005c3388f57049e4f3a027c005151207941c48225142d00ce72a8074802b0054011c01700063d8200ac01503d600cc00a80831542000c0118a4c8067000c011800514b9008e01183c3002e000c0194029800a000c39b89ca8047008c00a8083059e005c02783b507b2000c0148f60810b001455489fd00ff0bb4a0f404f800a000c0c580148047079400ac003002a008c50140338e963d82011c005002a285c1e180171ec200143a58a16802b005c7b08033002a05644278a5a802b00540198085000a2ab400280171ec20f044fe884f060100560508015002e07cc027803307520f043a58005155a2a24011889d05de0d6a019c04f0066005403f8e93002d01fe002809902b100ce00b807f009e3d84749953f00660f04014c00513fa2a240148a6c80ff01fc050c159000a005c0f98f61013329745508a4c80ff02140278005002e07cc7b0953f151229b41c48098809f01fc02780a100de12c451540a180de28ac0028aa914ba2ab400b80e309560f041d48a6d10e253dc0a2915f02c229f40f986331fd62a22027c04f00ff01fc0ac8a55025627aa03fc07f010b0f04916944880ff0014518404f80de28ac2c2801712163d5c366804f000a056c3a5404f800a01bc5158635155100ce255868910dd008e002884f0e9629b2002c023009e00341d18003001600144908082800b013c006800500060e8c39885ab00660f5434b85d512ba093c8cb86730cc24c140d28ed5137618c417c80eb0aaa4a32019c04f001a00142d5800323f6008c0ac8033076a013c00680031ec2162c1d1807f071e16c479e88f710e2))) (q (ReplayFast.packedGroup 6 0xdc68359067065a41ba1b2d14d0d1e487213fd25504fd0d8e12a824f01a10d8691b835f8542024a1aec1010e0607da1adc11900510d662cf91de86af0bd442143558536203213dc77704f509ce3e7915b1ed2207483c40e985860e8cabc824f01d24d1c1e6827304f9084e102906883d7060c50841dd86823da20c1c1fd03d505fe0bf82b1042505ce0b9818303ba05fc4788150820b0f441618104810714e40414227844e056a1a8ca210ef628c21a5c2a929bd0d1601f83fd00c715cc03140ad8b3e02b49c5426d8b2a09b21a1c4250c710836212820c867f109420940558946015219bc42b00a90cbe2148054865b109c02a432b88120152194c42d00a905c629c8170843f0e8c10f4323868e4d62143c381050d06068e68180814b0f6405240bf817e2a1a0a2c14505350c7e23f829a804b0dbc01242498bfa09220a4c14913150c761cd848c86371654257431981763a7a18ac0bb0d8d0c4e3b69228815b167c13b91610c5e107c00c812880b7016c50a408f815a023a188d2a5099e1e620b8c4cf133e4a940b880c8861b15bc7204307a7ee15c2180c1f100650be60148a6b14da03544f642f7941227945028a1511fe41da169cbf71eda121c296845f11a50a5e28f852502b909c626792f90ae1086ea03841e84130b4c2bb8028840b101c02a41ef802a28aa0edc6ab0896173a0e5c66b128202eca4d41c9937e25020d2ca31145228bc4358a20828b0e9c083c7710e9103ae22b829700a9038e12e840081b725640e540838af60e6c3e1915f08d6071c83d856706b10156041805501b5037e2cf84cf0f561fea06dc2f70349020e0ff81fb01050366138922080ab288c0fe808301b608141a383b300aa036407b8107071e56a4a6c881d103e07bc8ad87c322be215407184b703e20514448819910d21e0c3668653014e04c45fb93130a72076c0f4821a81b703dc1ec810703d207241db80df01b6007ca6c81f101d605142cd82f881bf0c0402ac0f7020e004402a80db03d207c40e48145076e41dc06f83a30412089c1f3405581d603dc083838f076a01541838205068e0c3202ac3b501ee0f64083838f00aa0c367f381e903910c1e07580f7020e0d340f883a303d20b0c0a2861b1d9a0722180c2b101b10bf689e91350e3e44fa17cd07701410bde0ff81fd14fd0bd62ab959a85e3167c61242ef9f5228320a2c14503fa27ca176c7a321ad0bae22d8186840b08140fe8a7085cb0ffcad783fc843738fc0e4412990fa181c48a84f908be0ffa087c0f7059902b610d82e5021e07a405681f102510b960fd821a85c3042c1098fc501f10b6e0fd8028844319b411086e9266d097ea0f91930e3906de3b88828819f05f438482cb254e033a0a7c25f036d050e0a7818b071a050a0a7c3890726053a16bc29b02b10a961278111022a30a40e582a4853703dc0144105820a544a14bd02b052e0a6c81342d58bb653ca169c57701ed0b464ce929a859b05640b380af0c1a04ea160c1591e5a02ba15fc3cd06290af68fa9528856b0a9c1ff42ada9b227ea153c04922c1087e9e5821f12f101fe3bb807e81eb1cb439580f48547062c0a781f70fba078a03ec77700f90a8601f92ba853f47fc1fe803f035d0a6e2139032852f10b460c407380e60cfc740936485272db461a8c6722b231ba148c3d121b9096e7f983070c06096a0a9c3a3043e054a146d01d255a48a2144c34d1de90a1e1bf88d684f3215c1fe887d0fb509d619493d284e3154c40f426d8df209961dc8fbc847f011497541858a4217742b84181aa063caa0b6c18101ee06120a8c15103fa27a207fcc6d188e31a4a338ad280db01b407f402586fa009417f4007896e001a00fc02901ee056401481e9079a0d04131801f1e721a5c052816d100a02bc0b182c31dae165c9188167027e0f948ad81d903ae03740ab8e7926e20dac1bf92bf1d81007e0f483cd068208fc16180af0282058c7d3801f07ca059a131c1f1005109863c382c084bf06b40b9860d029d09762fe86030d79096e024840282bf05b4057816302be46340ad425983e202ba129c10f242204ba124c44f244d090e1e687110cf1000e0018f06847f000c33a40f7800603da11ec0031df908e60018e32846f000ca59423580065292118c003293108b6001946e8457000c75e422780063c3a112c0031b6d088e00189a08437000c52c42158006328a109c003174d08460018d44841b000c256420780063432102c0031b4507de0018d9a83e7000c6dd41ef800638220f5c003181107960018db083c7000c6f241dd800633a20edc0031c1907560018c0e83a3000c6f541cd800638ea0e4c00317d5070e0018bcc8383000c5dd41b980062f720dbc0031be106b60018dd2834b000c6e3419b800636120c5c0031ac506260018d8c830b000c5214183800632ea0c0c00319d505fe0018b9082eb000c67041738006332a0b7c003129d05b60018c8c82d7000c61f4167800630aa0b1c00316f1057e0018c5e82b7000c6354159800632420a8c00315e9053e0018b3a828b000c5a2414380062c620a0c003192504ee0018c7a826f000c7124133800636b2097c0031bb904b60018c808257000c699412980062c22091c0031a81044e0018d36821f000c68e410b80063002083c0031c2104060018df281f3000c60a40f5800638f2078c0031a8d) (q (ReplayFast.packedGroup 6 0x32e50f8a1d14624ec451740bf806a02fc56a8028817f043c0fa8022814315dc89d4023822e00d408785a1096a1db41c184a1014219fc3b1875d243a0d9c51280cb273204140118f19150627c405f87cf0fa60e6c3e18791038e04440538a2b05661c1406d4023821e16843b680a10cfe48743b18367006a12d451280cb273228bc082810f0b421db4050867f243a1d8c1b38035096a0dcc51280cb0706008c53a89ef24221f3c3e1953b014e474c13e4023871e043c2d0876d0ec600d41d8802314560e4406c89f680470e3c01141118b2e039c22d8396820b043c2d0876d014219fc90e876306ce00d425a81170762289406593990aca0e0c4f58a4d1496296c1c6810522a204c40908a530b36292c39881cf03ae295c0ab853d015a12ec52a41059696292a065c117021e12d43b680350942041406589eb14a63d7c519845b2a7644943e38a5b107215dc9ae41059e324b5c35840cb8172032c1588150819700d42b690ef072228da050c117039e00d408781030b4212d43b6838301960d94062921d0c1e0b7451586f501422a5c08882128143165c2508035096a044c1c18115273204d4175845b040a293452d84990842041441e80a103ba292209ac03515062a8c210810514ce2a7c0a68220822b128401a84b502260454ad940cb894200d408784b50226045c09a8137022a56cc2dc813b05d6032a09dc10f0eda16843b183670eba12841c18035096a04d40e78a531466166c22d91250276296c159837b108904de01a810f273204dc5268a5314b6292c1db893109760d1c055413b9456295c10285d2826f043c2508035096a04d41758a2681b312ec1a380d9153d04d654b8a8114a229cc908838d0243456c40e95a8822f07fc08741159ebe02c41758a3e822727d44f582eb13ed044654b80e714a1043e01a802881db04b40a0892d02b500d625f84b7006a023e0f8810e806b0e0c25b811502ee04441c18035096e1a8c357866d0cc2023c9dc82e921b60d9c1b986a6806b045c01a40ab8b36028201ac4bf054a05ac25f84b7027604b422d80f702b21cac0b78383094204440f881e9015e08d40b192110b36039c0c387cf0fa61f0c40b87910f0621a424d8035024202ac195877f12561f940769018816f08c411b81b8811f12fc0f480a3011e0e8c25b8383049e1a9a047c135097e044416d80f7016e0a9413d808e816f0e0c954813503e2044408a84bf05b603dc0378777022606ac0ca8353064a0c84297883b016d044e25b8383097e43dc83290e323a60a5424b837d022504d608a84b707061a8c0bb407d80de01f2059c207026645640f9405783f607c405980570712057a059c1351dc202ca09ac1f103f602bc02b8389000602940fb81b903c60744a5b818a80af015c16b40b383e2000a02bc02904b204dc10c81bf000602cc1c480570372066c11e822b1121015e9a180290736015c369932b025e166c0df800303ee0ef439b825303b23b5c34b83d5100a037442f92e9029e22cc25b87931dfe0d6a02bc1bf0006140c11586d3045e12ec79688a9044604cc09a813922b6166c0ec81d700ae03844c94137816608640df802900060b3c1c4818303c607941a380a10b3604da10ccf3b0165066e36981ea81670b6c0598301000502ce1c48301015e066c05982a2833708b40c5819b0456536210bc7df2a0e39a210ace730e7d08462ba90b68413150c0d08305247906ce2df90f082eb42d42e090b282db0a6427681538bae030c010841e827b3e841948fc0823f408c873832f0652438c96c90f2821b40d41979106820b131443040c7a4860a12061c5d907e6119205cc38d0716054205ac7f12521001e003857302fa14f42ba834d053d001e014834d0586001c95485ed06ce030a003c1fb04121da43bb80b902fa02d42aa85570a6614ac38887090a72161c25b8941000e1af43b4869d0bb218fa05cc76902fa4d0c1a681fb016a082416185550aae528491882430eee1c2420f852b0a72161c00380b905c6252204fc5550aae027a061d0d705da15ec8e940b58af2098a051c163025a05048ac816a813f497c294408f811e0842001c02903d2056c051800301ee027c18580af027602d40bf80c30422183410a40c3856205b40ba907724221f3c08f8445051e0baa05ac02901ee056401481e902b6028c00180f7015e02d4052806f1c9a08e444840b587a20b0c1a680c7016a479438680c2816b0d341e881050e1a08ec1df80b4820b0f4478a80c326e1031e1d182168187315c38382c307a231dc18c868f061902d61d1834d05861cc40828241021a09d42ef825124aa04fc0a98f10814700a407b8f3902b6029476b82cd013f00a40ad80af01ee07a405a8f39014a0b3c0ac8163076e027c00f80a2816b03dc0ad80b5018e12dc10c867301863db4305829118ee1a4c2f3813d019e029209ec34d129502d60f4815b0006119c057838d061605fc09e816d02ea085483b92110f9e1f0c8af811f0f0621a4941873b0496190c01a80b50da21ea209ec15b056205aa08fc39b0e5606cc3e1915f0ffe1e0c434928325d200d408f813d0d9e09821cbc20509350e4e785922087230edc1a38fe6871307a4014438581d6170c81b8385066e44d21c2d1030b7e44321c1c4bd097200a2106c329286e1a2c106438189f253ba1bfc509223d0df64dd83671075) (ReplayFast.packedGroup 6 0x70c059c38f0645001605a82d7016600a400280f1056203bc0f880af048a484413981888167158405a82d7084602ca05ac1f7071206e405a81d102c2027461c80b503a20d7409781010b32027498740b58a060b5c18080af07360e240dc81b5025e04042cc81f7053603d43bb930325de22ec0c5915f261245f40f186cd0d9e14e4267814d262614040d6855508b60364844881701820ada04fd03f224e0cbc889409d871202da045c389046d01fe18080ae80fb135c421407394322784512405d8b3e001c29f817d0c7a276435586a500ba14bc9ff833b0a5a39cc26a894d1dd9017635286ab000e05f429f89d90c7a07d43b887090bea179c11484391086159c26b86511c820ccc1bc837306d6095c0d78b99296a049a020c00707061dc402086b702fa001c29f82a102fa0cec384871112824c62020c17d06761c4438482c92b4e031400383830a7e017402082c30bda3c441bb869d0c9a16ec0ce852301d501762cf84cf0ae6505c34e404182fa0cecad3805d018a001c0ff83830a7e10d4020405d8e2203142cf851d0d3a16eca0b404182fa001c29f877703ea010416482fb0b3e567442185570ace15a426b81fd013a06bc045805d0d4203fc13f94ba80bb001c1c1853f0eee167c0be81f500820cecad387111086155c2b384d72b3a15a404e81af0666017406786b71282085a02ec63d0d561a9411483148083167c73982152b3a14bc2ab85670ad242e404e81ae800f0174003804100fa01fc7268f45022e01ca03fc117023501f602085c3000d01060038035008200a429c800700ba05f413b959d054e1c4495480df083e569c010806f08e600441ac406fa2c20a9c2cf80110169010602e88ab02fa00a429e8041034e04dc3a7852f0e2201bc7504041808214f400384a100ba05f403e8385083e1c4417e407da39614bc2fe92e08083001c29e830100ba05f400c8041033e52d42509523070a56d49548e9a808314f4003805d02fa0a2429e81af06820102037c9452635010623d931b00863a3a003c17d008201bc2cf853d03ea1fec17883570b8a1c442ba8007083e0064a5a82e480df016c1c4804124260174180820101ee027c03781a7033a01f40d38633060a0e8c82e95110d7901be04f80412426016c02e817d00fe030c0d0806f0f460c12061c2a101c501fe1c48301040203dc1a681ab00fd027e020921300b60c0402e84cf0a72030c1a0834d033e050c280809f25b24af407640c38a72133c02e817d01861d3c0ce82e72715030e29c804100220174455817d035e13ec15080c280df01bc08f40c384ba0ffc06192a92b4e0cec29187110b45030e29780eb0e2218fa020c0410a7a14e4061811b805203dc02b87768187010429e82da80b707fc16d404182fa0104297805b01d61c449284073871201ca050d10b0e4a441202dc05b05b6016c02081d305361dda02dc1a702fa010402e81ed03ea567442181fd026e016c033835e80b70b248bd8249034600fc05083710126215c5fb955b0186016c4f38a1d28ce28a2061c3cd09010106954817d00820cec1a7830101860e240018072818705f4954804106764b641a781ed0b3e07f4296827725521db406185d70c5610041fd94ad008a461c5fb867314320a4c1588a1a818709dc9548309083e006420088570bb21adc15f869c80831c4428e83090082107a05ad1ff07fe030c27640418e1e02d408d81ff03fa0c0437a804106820482020c0411d5504864ff835113cd046e18082db00e71ddc07b820080bb05f402e801100e6167c29e85c3023609dc090938b0e121c448a0841f003204a43b893dc825304a409ac13d1cc5046e02e80730ee20174039853d0b3e00440be86ef29ba046c0ce9311026a210c1b6856709aa0e0208dc6ef069a054403940a1807e09e2039c05d005203dc05086ef0ed201ca050c0f71c9a01ce0fd877680bb0284014805d034e0d34050921301ee1bbc168899d0a7200d435d811b072a191c07590c10bb60b2c1e692a900e5017602e80a1005203dc37782c302fa00d409d801305d904ee1aa85f50c021af202ec0a100ba4aa4014817d0a7214bc38887090276053437482890bce4adc01a8646827703dc93c405d814205f4164833b0e121c4429c805d2716155489d9213005200d408d82c324ea0a2c1ca411ba7ba01ac35e405d82fa0cec38895a7059214e4050874f035e04c40a384fd02361cbc02e852282371b3416040a182fa167c29e813b023615cc3fd92a727161c2438892a9083e008400c80df035e053416480a10dda1764ad380110a4612d423240df899e167c0be92a70ae614f41a68247033e037c031411b8a7a05f40ab834d0236501c0a789150a5d053e3778577280e046c2cf92a9029e14b40c684d5113646c20a7c41f004215dc397859f108a0db40a7852282af04ec0a8c53d02fa17340d7414f8b9e119209dc53d0b3e173c0be853d034e1d3cace829e826f0d340fe819d0c660c141b394f90bd904d61a682c3024214f40be8289264a07f42e194f9067606dca6241218a7a167c1a6817d029a4e2c3a7828881431dc40504115a05214f42df910303fa0ca488785fd145618fc194910f0c46188488a831302271be4518411185022862087ca892b5229f2082c3b3097502e605c832281cf3d9458640db94ea039c5254047808e27ba06cd1b7258d)))) (q (q (ReplayFast.packedGroup 6 0x148c23185e7019e0562061c075037a4602002c0b3025a064c0754001824e064c0ce80b30232001404780a90ca6030401f86030186022c04e8001005e100c298867308ea14bc3f981cb09d21c4418280ca805f04c40178100824f02cc00280c1024e053c0758135027a02ac267801102ba055c8e040cb819627fa09ec0b32a06215c1508011052d049e30180b3023200140548653060203040a886ab0872049c078808b023e14a409e8ff3101a0c144f38a2f143a097c51441518c0602cc08c8005011e016c054865306020304075935b01760544041809d000207240ab8403099e15c432485e702b606bc296814d0e1205620adc08f00b602a40be91f92a16056606582f682af02cc060801b0542147c183415181660464002808f00b602a406080f1011604f40d7817d03be27fc5148a2f14421b4c48b410b83be0502035c0b302fa1c240854005811e016c054830101660d040d3819502a2050c03586ab0bf2042c37a815712b2048400294de82af042c37a8341028e0482035c0b3034e06540a88143018203ac3018417017601ac1f689410bca0722035c0b3034e06540a881430c0602ec0758119033e023c02d80a906020304035834d235e055c06b90010cfa1fcc3f382bb0c92192c1c080e32a02100ca5682af29bd055e0608959074613540a382c70a5a5134071825a80d702cc0d3819502a2050c30180bb01d604640cf808f00b602a418080c106a6033c4ac82bb0bce01ac06b83af0c96038c3f38403295a42c4a6f4151832a067c0d3808f00b602a4059800702a204d407581190182055c0558101099e038c13794830c5e1b8472d84f882af03ac42b9503003219cca56880f29bd0546059814f81821aac34f80f101c20af20a3c0c12979050e4ec935a828346f4090413d8092476a09dc0c109f101f6897911b065a4422001c07d0005017602e800280830104001406f80de000a08ac115000504e61088002826f082400140c5818a000a099c175000504c6ace8002825f0d94001412d9086000a031c063000504ae1a2800282530d64001412783b6000a056c0ad0005041e0838002824b230c00141238626000a08fc2f50005046e1728002823306dc0014117856a000a085c2f100050426146800281ab0354001400b8016000a080c277000503fe2a0800281f3422c00140f795aa000a07ac89f000503c63fd800281df18dc00140ed8212000a074c5ff00050396442800281c7458400140e18b9e000a06fcc65000503669cc8002818749a400140c18b3e000a05bc535000502d62a18002816714f400140af8a76000a055c573000502a60fe8002814b151c00140a38ee2000a04ec76d0005025e2d0800281231dd4001408f83da000a046c4b50005022e2e28002810f170c00140838b76000a03fc5b7000501d62ba800280af189403a40538bae1002027c04f151100d62e08002805316fc001401f800603ac2508384801b06cc001400587aa014a001c003005207ec0ad4003805200d41c483d9003e0b5c03f8301015e001400180f9126200340c480dd04e6025a002c2d700520c041ec800500ae136c11380af071204b40b18931015501fe014808f0712020c1ec8029006a015c0f8800304560b5c113807e8107007c0a0407f815e0e3c1ec8389247e06641ee826b103e020c0b9401f86020f6414d874d0eee00a401a807f0d7a194c35d867f05ae0e3c00283b9071202bc0cc907b2286007c8c582e080ff021c1ec874d000a0b5c1c783b9071201fc0ea8aa104da4f040e08341003e0c0445d80af1ed205fa03fc08707b21d3400283b9005200d403f801f060204b48ac800d289e048a03fc59d07b21d3416b838f05361ddc1dc8029006a4ccc33f86b90ca6066403f408787b20a6c3a68777010e0f643a682d7000a0ee401480350712001c0be853f0c7618f429781f10dea1c24057812d0bce16643a988bb22be41ec32986b90d22028a043c3d90e9a001421c8006801b00341c48162801b0b5c0578005025a0e3c014809d10d2071405381310232069c0468091010e064c00380a505860034093836706e63dcc181828326fe1b34329873d115222c48ad8839242203c40958267275900360028029000e029416782d7071e02bc0e2813110d2029c0968389046a0f349a780e90dea3dcc1b582ab0cfe022c40e800c811715841c7808b053603d48ad915710b245b404b81d70eae0c740e684c5040a142a04ec12d0f82456c90887cb116a1f0c40f82d7071e455c04e80f1049a193c390917c813b1f0c40f800d800a022c16b838f003e0f72002c2d7060202bc05a80b3013a025c002800d22b6030204ec0b5013a0b5c00280b3001a0c040578561018202dc0549363026503063e088a907ca21a483d80a70ca608b49a38166816f03840728301015e06d41c7829b01ea456c8ab916d03ae02a49b1864f27b61a0c34084951092141c35f812502d21eec3bf881510fe04e436c8f2c81530d1c0f9400d816615840da82d7016a0e3c04e829b01ea02dc006813303e60894180866307ba099499980af0a0e20740548392801b0e3c2b0866302c207340068264816f02d4059809d05ae0e3c1ee881d22b6025c06e881f0f86455c0028029006a0c040578869014e046404881a9070e0502059c389016a070c07c810b01660b5a002c2d7016a00141c4810b01f2) (q (ReplayFast.packedGroup 6 0x2ec0614017814a0e0c00180eb0232030400b85670ad215ac26a851d0702021200bc003014a0e0c024818f01d6105c9ad808f0152046400080c1002e01d407a83eb0176030c015813f0376120c16980ca802f02940c780c10a5a000c1c1805b000a00b4024935b015200041808ff30806176401780c50062009434e829d002e035ca35915302a9005e1c18ff30152000418082810f4a005a012c383004900c60628001060200c40208b6e805f0e0c000899b013a1af2016c60707062ca448a86c1101a0dec08c8712802f002482b8009209a00b438f905b20b2028c04e801713360d34021402d8012414a00bc0090706069c8279015002e119c1064017834e40547f98403209600b4024904501121f8419e801700a206548234009816a02940d48029006a002401780a500bd00be8fa802e801300d40d581a9015202940598009041601bcac29365217501be01a802900de029408a9129065e4102037c0a5016a06ac3d1813680271c5c3148713079a524a005c7170c521c4c3648334801306ac0378009011a02cc05a94dd25fa029420d86ef0152065c01a87a310fa0524176801303de4454895832f2085002605280b5016601bc08381450cde0364005836906ce501c004841b25fa02640cb81ab067202cc51580a5016a28647458269040a1e8c099406f81ea027407b81ab0152016c037807b01b2537a03dc0a5016a1bbc3d1887d0c0e052440682ed06ce03e2037c08d015203d405280b5013a02cc0848a2b00b60c040d081ab0352025c105802f0bfa1e8c097830500de269c162406fa47a3a2c10290e080b31344360812480af0304057808a80a7044c515402f80a6015c017832f2071014e8919103066e40c2017c32d00ad003e95686ba80130164007802f065e4464004805280b3002400790ff021a014e01a809e805f0024007902d021a00d481f400f8052021c89c4009801e0024037912c801301640078053001256148d380192a4604a4239802e80b3003c029800900f2030403d811b0036006420f80590bae0fec27c811680a73f642fe8e6a801f014c007903480d3181c3dc83ff0036006403c8059027500de317936500f6107c00c811a801f01a405b81f900d202dc3d1901f0bde146480d8517001e144c0608e6d0012120c80b92a9006e408410787e523a20874167871f20764ad410d406980d213cc81d901d0e3e003a03dc16d23fd014e194806f2232014c3d690d521964d9403c82f3213e003c23e9071041e031c82a4053865201bc88c8fc70012030402980ab099e15c423981532159014e0fc92a921aa020482a80c10a063f1c004807508e615c4291851f001e427c18b820f0fd21fac945833d28860a1484290710092014c1844069883a01a420d406f816602d406f841d00d3175c236405f816a02cc6184057a21e0ca48144055a24240dc197910c807b06ec2698482807347d41fd81a307fa175c03d80ea80630f3447185ed02a900362f389490079000e05980a903260184098852f025a000c2b4856b09aa0034018803900aa0ccc867809b189242e419882550e4a523c8854055807200340c980b3015201840038c49219d00e6018800d032602cc0548061026200fc0d3819d007241f402a87a310fa0c1485482d91439015628180b3032602a403081310492003401c84490002435484990d30bd6017c309833f105e222c1a140398062064c05980a900c204b426a856b0ad214bc0988249000600fc0ce850301e6019c62490b90662024c015830b04aa0254a478055213a420c862805f023a00e202ac0550e4a421a02ac61300aa1c94850405580be0152018c00d032602cc0548061026209240d3819d0a06015c866907f212a437c8748c49023a017c309830b006100e697382030072264202bc00d032602cc0d3800718924332006c0a900c2064c0d3819d0166003402b90de80c300fc034843b0125015e01f80c10a06015c049892900d2092443e80a080af10ec04d9097064e4202006c03f0326069c0ce80b30a061014030861f02620924006909d00de112419f8001105e015c84f406f81664254202813100b6001c3d1887d05be0c14622400d8c3e01840548503001a0c3c037833f000e287a037c30f10621fb4119400d832602cc20281310492187c03081a70a0643a40068449067e000441790eb00af222c2f58342801b0924874832d21ca021c0064055823a00c6416833e805f016c002402580021ada010ca2500aa289a002c0b301e20274002802101c6009407681310c4605f4a264025816603043128439000e51341884021800a02cc08c80f10d4a027404780a90602063c0a681310872001c02b82f705f200c40128021021e03540b2402593c62ab2010c4cf0156030440e881f22b61e9c23580e6800b0084267800501e20274059811900de00940c9802e80df02cc0608195254a18bca26834d24f1009626780050166008427f81af0a4e05ec30380ab0002030403780250dc205c406783f1082a26cc2f381bd282e08a2067c0ab00c604d400d89da80df008405984ff035e05f4054808f01e2027408c80ca804303c404e80b30232023c05480ef00420fa400380ca8043038c0ce84cf000a02cc010814b082e04d4037402181e2038c0c784cf000a02cc06092a50c5e03bc04e81190156023c0548301004206f420f83ef0176) (ReplayFast.packedGroup 5 0x3401d8015217e009c0548001006611dc016955b01ea069c0c9800b06c60d8435e86b709ee01fc00984f90109002e00681a7002a001c0548001217e28ac01d8027011e4bec23b802d00ce03d40c98371154a1be4008800b00fe120c27c802a80171acc89f8013001500b6054809280571344042875b0d6d009e0008015001a00ec43e8401239a176c2eb80f50e26069c0424015801a00eca91800d007602a40198015004b034c0494015801a000407a8025033a0052012c00d0326016c054800d011e03d401d92db0066069c011c33b0215005e054958b1549005602c8070801b02a400080071456003407a804501d6548c04784770066029c00b80910d4a004401180bd004e0374081925700da0d8c982946d06ea01fc27694db0682009400a8597009e21dc1c989fc804f001c0068023017a03ac00b8091015203d40229523011e00cc01386270022011403f803d005601dc0bc810a804f001c92880ea8047001c075800d002e1a940088091015242fc02295230bfa00ccaad929701a2009c11480230bce134403f80c88047189c1a54017800e0152006c23f01d5001e00080a90066001c0548442800f00040548033000e02a4069841c800f19cc00092ad2b0a1ada001c0530241000606080b30002001c00180f501c20c0404780910152042a001c3010002000c00680f70302016c05494de801b000400187b923ea02cc00383fb133600e4002c08705f9000e002805b000603c404780a91432003407b802314060ac4504400d800a016c0008003015228645128007001a3a8c02380b1144e02e44f8400d816602a4002800301ae416a002c091010e0012001c0b30156133c00091d3000e02a406082870006049408b818f0bae14ac953826f083e00dc069836d04f9000e06084cf01560a1c07891d30b9a181c03185cb003609f41b6836f0e8601a41388185015900061c1800d032a000c05281430002005c0a3809d07061af435c863d1c85005e02d8383001a00141a0808f0152029408c8301005a0d344e58f090772005c78181ea802f0f1491e802f1122005a017caa714d630dc4fd402d80b60c04054808f001a0d040a0402593ca28240668a16802f0ab44fc400d8706016c00280a9014a00341c181191452287c5108105145d003600b83830c76000402d800500ba01ac31e80570ab2003404780a9018a3aaa00bc00301520e0c052811900020c0406080eb002e06bc2938025005e00b41f8804b008a006c04286ef25321bac10f82ff0bc61e941b684650d86020c82d402f870603ac2938607010900b61c1805b000a100a012c0a50706000c075851f26b603041f683eb1366))) (q (q (ReplayFast.packedGroup 4 0x23403c8007003e0004001808d007e0ffc30382d50009001e0478003015202fc4ff40038002001cac2800f0016000402d808f068202a4019809d0152000a003c00b034e002402a80090016069c075819f000e1aac0098bf700221e8c02581e72625004e8e980108017016c00540118152003607d81108017002c00680a900410036006800b00020024054803301ea023c008803f1ea2024c032806700260dc40ce802301520b5420080590e2618a472b807c8027004400480a9007e024c0338065011e03d401992b700450046004808f000e03a407a800d001602a407592510c46189c31080550d5604e400894ad22f2548c0d7833b029a032a008c0a9009a289a006c009000202a4030936525b202142e690cb035d002e005800126ca002496c91e28017023c0008009015228ac003800b01ea003492886230c4e18841bf819300aa1aac09c917920d60aa400b400d801200040548a2b001603d4075803f03260674049837f00ce1c5c16a95a7080201643898629224201fc008800d02ba1ada006c4eb2239002e04780090002002c075803f032606741ff837f02560b5404e811e80170024054800125d6494400d80190542188c3138621003a048c0c880fd002e41aa003c009001a00ec0548033004a001c00a800b1f823e841968f828017) (ReplayFast.packedGroup 3 0x25c07b80db04ba04ba007c08f13fd002e04789ff0016003604e8a308017165c0da87d70e56001c51280330006002c4fe89f705720032005c0030706029408f80090f9e002c0068aa9015611aa006c09701fe28a2005ceb90f9d002602d8a20800f000c05280f5000a016c1f481a4800b00cc0018383014a016c072808f144200140a28113143a0d2409040058006028c02d8383014a036450c80e50066289406b8005063e06c405880a520b5001600180a30706029406c8a19011e03940198a2701ae289422d905b03c202c417783c513f206d418d4003800600a400180050d5a023405491d307b60032002c0010006)) (q (ReplayFast.packedGroup 1 0x28bc00781cf0012000c3a68007000a00cc02d881b0f86457c039811313ce048449883411ed22872001c00d001600240078a310006165c7288e3f0706) (ReplayFast.packedGroup 0 0x18001015228aa001c0a9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40946 : (runProg 6 (evenMask 217) (s40946,get4 s40946 0) p40946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h60 h64 h76 h80 h84 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,Z6694,(R u1 Z3 1)⟩,⟨(R u80 Z827 80),(R Z4769 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5287 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2553 113),(R Z5762 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3773,(R Z7258 u44 44),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1144 u88 88),(R Z4850 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z1967 98),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2801,Z6030,Z2801,Z2801⟩⟩,⟨⟨(R Z349 u103 103),Z4139,Z7774,(R Z349 u103 103)⟩,⟨Z1355,Z5105,Z1355,Z1355⟩,⟨Z2185,Z5519,Z2185,Z2185⟩,⟨Z3015,Z6244,Z3015,Z3015⟩⟩,⟨⟨Z551,Z4413,Z551,Z551⟩,⟨(R u93 Z1497 93),Z5209,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),(R Z5631 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3321,Z6572,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3618,Z6813,(R u65 Z24 65)⟩,⟨Z927,(R (R (R Z4788 u8 8) u20 20) u84 84),Z927,Z927⟩,⟨(R Z1815 u97 97),(R (R Z5317 u20 20) u84 84),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2602 113),Z5806,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7380 u44 44),(R u65 Z232 65)⟩,⟨Z1192,(R (R Z4877 u8 8) u103 103),Z1192,Z1192⟩,⟨Z2030,Z5425,Z2030,Z2030⟩,⟨(R u120 Z2868 120),Z6078,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4207,(R (R Z7802 u44 44) u64 64),(R u1 Z415 1)⟩,⟨Z1391,Z5128,Z1391,Z1391⟩,⟨Z2231,Z5541,Z2231,Z2231⟩,⟨(R u60 Z3056 60),Z6372,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4493,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u93 Z1530 93),(R Z5227 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),(R Z5664 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3357,(R Z6602 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R Z6882 u64 64),(R u65 Z66 65)⟩,⟨(R Z985 u84 84),(R Z4806 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1852,(R (R Z5338 u20 20) u84 84),Z1852,Z1852⟩,⟨(R u49 Z2682 49),Z5935,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3885,Z7544,Z286⟩,⟨Z1278,Z5066,Z1278,Z1278⟩,⟨(R Z2078 u103 103),Z5454,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2921 113),Z6118,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4266 u20 20) u84 84),Z7835,(R u76 Z489 76)⟩,⟨Z1413,Z5148,Z1413,Z1413⟩,⟨Z2279,Z5572,Z2279,Z2279⟩,⟨Z3202,Z6414,Z3202,Z3202⟩⟩,⟨⟨Z688,Z4551,Z688,Z688⟩,⟨(R u29 Z1567 29),Z5247,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2480 80),(R Z5709 u103 103),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3451,(R Z6630 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R Z7100 u44 44),(R u1 Z104 1)⟩,⟨(R u24 Z1098 24),(R Z4827 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1906 109),(R (R Z5361 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2764 120),Z6000,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z315,(R Z4005 u8 8),Z7702,Z315⟩,⟨Z1329,(R (R Z5087 u20 20) u84 84),Z1329,Z1329⟩,⟨(R (R (R Z2158 u34 34) u44 44) u46 46),(R Z5483 u103 103),(R (R (R Z2158 u34 34) u44 44) u46 46),(R (R (R Z2158 u34 34) u44 44) u46 46)⟩,⟨Z2982,(R Z6166 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z531,Z4317,Z531,Z531⟩,⟨(R u29 Z1476 29),Z5186,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z5602,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,Z6500,Z3260,Z3260⟩⟩,⟨⟨Z767,Z4707,Z767,Z767⟩,⟨(R Z1654 u88 88),Z5267,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),(R Z5731 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z6664,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z6702,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4773 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5293,Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z5769,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z174,Z3795,(R (R Z7277 u44 44) u64 64),Z174⟩,⟨Z1148,(R Z4858 u8 8),Z1148,Z1148⟩,⟨Z1978,(R (R Z5401 u20 20) u84 84),Z1978,Z1978⟩,⟨(R Z2810 u56 56),Z6046,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z380,(R Z4159 u103 103),(R Z7778 u44 44),Z380⟩,⟨Z1359,Z5110,Z1359,Z1359⟩,⟨Z2209,Z5525,Z2209,Z2209⟩,⟨Z3041,(R Z6268 u44 44),Z3041,Z3041⟩⟩,⟨⟨Z557,Z4425,Z557,Z557⟩,⟨(R u29 Z1501 29),Z5213,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z5641,Z2382,Z2382⟩,⟨Z3327,Z6580,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z6855 u64 64),(R u65 Z29 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4792 u8 8) u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1825,(R (R Z5321 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z5826 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,Z3873,(R Z7494 u44 44),Z255⟩,⟨(R Z1197 u88 88),(R Z4888 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,Z5432,Z2041,Z2041⟩,⟨(R u120 Z2874 120),Z6086,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4223 u103 103),(R Z7816 u64 64),(R u65 Z441 65)⟩,⟨Z1400,Z5132,Z1400,Z1400⟩,⟨Z2236,Z5546,Z2236,Z2236⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6378,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4517,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u93 Z1534 93),Z5233,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2424 109),Z5675,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3378,Z6608,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3699,Z6951,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u29 Z1044 29),(R Z4813 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1857 98),(R (R Z5342 u20 20) u84 84),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2713 113),Z5960,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z290,(R (R (R Z3985 u8 8) u20 20) u84 84),(R (R Z7551 u44 44) u64 64),Z290⟩,⟨(R u93 Z1292 93),Z5072,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2090 45),Z5458,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2934 113),Z6138,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4273 u20 20) u84 84),Z7846,(R u76 Z499 76)⟩,⟨(R u60 Z1426 60),(R Z5157 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2289 u124 124),Z5586,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3208,(R Z6422 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R Z696 u46 46),Z4613,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u93 Z1581 93),Z5251,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z5715,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,(R Z6638 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7144 u64 64),(R u65 Z118 65)⟩,⟨(R u24 Z1108 24),(R Z4831 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1934,(R (R Z5366 u20 20) u84 84),Z1934,Z1934⟩,⟨(R u120 Z2771 120),Z6008,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4015 u8 8),(R Z7712 u44 44),(R Z321 u8 8)⟩,⟨Z1341,Z5091,Z1341,Z1341⟩,⟨Z2165,Z5494,Z2165,Z2165⟩,⟨Z2992,Z6192,Z2992,Z2992⟩⟩,⟨⟨(R Z536 u12 12),Z4347,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R Z5609 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3293,Z6510,Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4753 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u98 Z1749 98),Z5271,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2522,Z5737,Z2522,Z2522⟩,⟨Z3503,(R Z6672 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R Z6711 u64 64),(R u1 Z13 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4777 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1788,Z5301,Z1788,Z1788⟩,⟨(R u49 Z2577 49),Z5781,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3813,(R Z7313 u44 44),(R u76 Z185 76)⟩,⟨(R u24 Z1154 24),(R Z4863 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1989,(R (R Z5410 u20 20) u84 84),Z1989,Z1989⟩,⟨(R u120 Z2817 120),Z6058,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u80 Z388 80),Z4183,Z7789,(R u80 Z388 80)⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨(R Z2214 u44 44),Z5531,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3045,Z6286,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z595 76),Z4443,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1505 29),Z5217,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z5653,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,Z6588,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R Z6862 u64 64),(R u1 Z37 1)⟩,⟨(R Z959 u20 20),(R (R (R Z4798 u8 8) u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1840 u34 34) u44 44),(R (R Z5327 u20 20) u84 84),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u113 Z2616 113),Z5838,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,Z3877,Z7531,Z267⟩,⟨(R u24 Z1203 24),Z5058,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u120 Z2068 120),Z5438,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2883 120),Z6094,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z459,Z4250,(R Z7820 u44 44),Z459⟩,⟨Z1404,Z5138,Z1404,Z1404⟩,⟨Z2240,Z5553,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6386,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z618,Z4529,Z618,Z618⟩,⟨Z1553,Z5237,Z1553,Z1553⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5688,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3412,Z6615,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,Z7011,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R Z4817 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1861,(R (R Z5350 u20 20) u84 84),Z1861,Z1861⟩,⟨Z2731,Z5974,Z2731,Z2731⟩⟩,⟨⟨Z294,(R Z3990 u8 8),(R Z7611 u64 64),Z294⟩,⟨Z1309,(R (R Z5076 u20 20) u84 84),Z1309,Z1309⟩,⟨(R u109 Z2115 109),Z5464,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2957 60),Z6146,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z504,(R (R Z4295 u20 20) u84 84),Z504,Z504⟩,⟨(R u76 Z1451 76),(R Z5166 u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2307 45),(R Z5590 u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3233 u64 64),Z6430,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z741,(R Z4647 u103 103),Z741,Z741⟩,⟨(R u93 Z1592 93),Z5257,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2500 49),Z5719,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3463,(R (R Z6650 u44 44) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7153 u44 44),(R u65 Z128 65)⟩,⟨Z1127,(R Z4839 u8 8),Z1127,Z1127⟩,⟨(R Z1948 u46 46),(R (R (R Z5374 u20 20) u84 84) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2775 120),Z6016,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z329,(R Z4027 u8 8),(R (R Z7717 u44 44) u64 64),Z329⟩,⟨Z1346,Z5095,Z1346,Z1346⟩,⟨Z2174,Z5509,Z2174,Z2174⟩,⟨(R Z2996 u124 124),Z6214,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4369,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),(R (R Z5199 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5619,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3304 120),Z6518,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4757 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u98 Z1753 98),(R Z5277 u103 103),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2527 49),Z5745,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3522,Z6680,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z6735,(R u65 Z19 65)⟩,⟨(R Z905 u20 20),(R (R (R Z4784 u8 8) u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1811,(R (R Z5313 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u49 Z2588 49),Z5797,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3824,(R Z7370 u44 44),(R u1 Z206 1)⟩,⟨Z1167,(R Z4869 u8 8),Z1167,Z1167⟩,⟨Z1998,Z5419,Z1998,Z1998⟩,⟨Z2828,Z6070,Z2828,Z2828⟩⟩,⟨⟨(R Z402 u88 88),Z4198,(R Z7798 u44 44),(R Z402 u88 88)⟩,⟨Z1382,Z5122,Z1382,Z1382⟩,⟨Z2224,Z5535,Z2224,Z2224⟩,⟨(R Z3049 u124 124),Z6360,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z600 76),Z4469,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1509 29),Z5223,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2396 45),Z5657,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3351,Z6596,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R Z6873 u64 64),(R u1 Z43 1)⟩,⟨Z981,(R Z4802 u8 8),Z981,Z981⟩,⟨(R u98 Z1847 98),(R (R Z5331 u20 20) u84 84),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5855,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z277,Z3881,Z7540,Z277⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z5062,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u120 Z2073 120),(R Z5446 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6106,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z477,(R (R Z4261 u20 20) u84 84),(R (R Z7826 u44 44) u64 64),Z477⟩,⟨Z1409,Z5142,Z1409,Z1409⟩,⟨(R u76 Z2272 76),(R Z5564 u103 103),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6394,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4546,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),Z5241,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2476 80),Z5696,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3422,Z6622,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R Z7020 u44 44),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),(R Z4821 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,(R (R Z5354 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2754,Z5988,Z2754,Z2754⟩⟩,⟨⟨Z298,(R Z3997 u8 8),(R (R Z7617 u44 44) u64 64),Z298⟩,⟨Z1321,(R (R (R Z5080 u20 20) u84 84) u103 103),Z1321,Z1321⟩,⟨(R Z2133 u97 97),Z5476,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2963,Z6156,Z2963,Z2963⟩⟩,⟨⟨Z524,(R (R Z4310 u20 20) u84 84),Z524,Z524⟩,⟨(R u29 Z1471 29),Z5173,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z5598,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3242,Z6440,Z3242,Z3242⟩⟩,⟨⟨(R Z748 u16 16),Z4675,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z5261,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z5725 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z6656,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7181 u44 44),Z141⟩,⟨Z1140,(R Z4844 u8 8),Z1140,Z1140⟩,⟨(R u98 Z1961 98),(R (R Z5384 u20 20) u84 84),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2779,Z6024,Z2779,Z2779⟩⟩,⟨⟨Z340,Z4123,(R Z7731 u64 64),Z340⟩,⟨Z1350,Z5101,Z1350,Z1350⟩,⟨(R u98 Z2179 98),(R Z5513 u103 103),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u60 Z3005 60),(R Z6230 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4387,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1493 93),(R (R Z5203 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z5625 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,Z6528,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z818 80),(R Z4761 u8 8),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u98 Z1758 98),Z5283,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2549 113),Z5754,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3547,Z6684,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,Z6696,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4770 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5290 u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z5763 u103 103),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3778,(R Z7272 u44 44),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1145 u88 88),(R (R Z4851 u8 8) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z1968 98),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2804,Z6034,Z2804,Z2804⟩⟩,⟨⟨(R Z350 u103 103),Z4143,(R Z7775 u64 64),(R Z350 u103 103)⟩,⟨Z1356,Z5106,Z1356,Z1356⟩,⟨Z2189,Z5520,Z2189,Z2189⟩,⟨Z3018,Z6258,Z3018,Z3018⟩⟩,⟨⟨Z554,Z4414,Z554,Z554⟩,⟨(R u93 Z1498 93),Z5210,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z5632,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3323,(R Z6574 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,(R Z6838 u64 64),(R u65 Z25 65)⟩,⟨Z929,(R (R (R Z4789 u8 8) u20 20) u84 84),Z929,Z929⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5318 u20 20) u84 84),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z5810,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R (R Z7382 u44 44) u64 64),(R u65 Z233 65)⟩,⟨Z1193,(R (R Z4881 u8 8) u103 103),Z1193,Z1193⟩,⟨Z2031,Z5426,Z2031,Z2031⟩,⟨(R u120 Z2869 120),Z6080,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4209,(R Z7807 u64 64),(R u1 Z420 1)⟩,⟨Z1394,Z5129,Z1394,Z1394⟩,⟨Z2232,Z5542,Z2232,Z2232⟩,⟨(R u60 Z3061 60),(R Z6374 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z606 76),Z4505,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1531 93),Z5228,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z5667,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,(R Z6603 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R Z6883 u64 64),(R u65 Z67 65)⟩,⟨(R Z986 u84 84),(R Z4808 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1854,(R (R Z5339 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u49 Z2688 49),Z5954,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z287,Z3886,(R Z7545 u64 64),Z287⟩,⟨(R u93 Z1281 93),Z5067,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z5455,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z6120,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,(R (R Z4267 u20 20) u84 84),(R Z7841 u64 64),Z495⟩,⟨Z1414,(R Z5149 u103 103),Z1414,Z1414⟩,⟨(R u76 Z2281 76),Z5575,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3205,Z6416,Z3205,Z3205⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4563,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1568 29),Z5248,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2481 80),Z5710,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3452,(R Z6632 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7106 u64 64),(R u65 Z115 65)⟩,⟨(R u24 Z1099 24),(R Z4828 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1917 109),(R (R Z5362 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,(R Z6002 u44 44),Z2768,Z2768⟩⟩,⟨⟨Z317,(R Z4006 u8 8),(R Z7704 u64 64),Z317⟩,⟨Z1330,Z5088,Z1330,Z1330⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5486 u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2989,(R Z6168 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z533 u12 12),Z4325,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1477 29),Z5192,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5603,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,Z6502,Z3261,Z3261⟩⟩,⟨⟨Z776,Z4731,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5268,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z5732,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,Z6666,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3569,Z6704,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4774 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z5296,Z1782,Z1782⟩,⟨(R u113 (R u98 Z2558 98) 113),Z5772,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3799,Z7285,(R u76 Z176 76)⟩,⟨(R u24 Z1149 24),(R Z4859 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1983,(R (R Z5402 u20 20) u84 84),Z1983,Z1983⟩,⟨(R Z2811 u56 56),Z6048,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u80 Z381 80),Z4163,(R Z7779 u44 44),(R u80 Z381 80)⟩,⟨Z1360,Z5113,Z1360,Z1360⟩,⟨(R Z2210 u44 44),Z5526,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3042,Z6270,Z3042,Z3042⟩⟩,⟨⟨Z558,Z4427,Z558,Z558⟩,⟨(R u29 Z1502 29),(R Z5214 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z5645,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,Z6582,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3645,(R Z6856 u44 44),(R (R u65 Z34 65) u97 97)⟩,⟨Z934,(R (R (R Z4793 u8 8) u20 20) u84 84),Z934,Z934⟩,⟨Z1828,(R (R Z5322 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z5827 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,Z3874,Z7497,Z256⟩,⟨(R Z1198 u88 88),(R Z4897 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5434,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2877 120),Z6088,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4227,(R Z7817 u64 64),(R u65 Z446 65)⟩,⟨Z1401,Z5133,Z1401,Z1401⟩,⟨Z2237,Z5549,Z2237,Z2237⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6380,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z4521 u103 103),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u93 Z1535 93),Z5234,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z5679,Z2435,Z2435⟩,⟨Z3382,Z6610,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3703,(R Z6952 u44 44),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u29 Z1056 29),(R Z4814 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u98 Z1858 98),(R (R Z5343 u20 20) u84 84),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2714 113),Z5962,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z291,(R (R (R Z3986 u8 8) u20 20) u84 84),Z7559,Z291⟩,⟨(R u93 Z1293 93),(R (R Z5073 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2096 45),Z5459,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2942,Z6140,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4275 u20 20) u84 84),(R Z7848 u64 64),(R u76 Z500 76)⟩,⟨Z1440,Z5160,Z1440,Z1440⟩,⟨(R u45 Z2302 45),Z5587,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3209,(R Z6424 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z708 80),(R Z4623 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1583 93),Z5252,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z5716,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3458,(R Z6644 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R Z7145 u44 44),(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),(R Z4836 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1940,(R (R Z5368 u20 20) u84 84),Z1940,Z1940⟩,⟨(R u120 Z2772 120),Z6010,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4017 u8 8) u103 103),(R Z7713 u44 44),(R Z323 u8 8)⟩,⟨Z1342,Z5092,Z1342,Z1342⟩,⟨(R u98 Z2170 98),Z5501,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z2993 u124 124),Z6200,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z537 u12 12),Z4351,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z5612,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3294,Z6512,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4754 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u98 Z1750 98),Z5272,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2523 49),Z5738,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,Z6674,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R Z6712 u64 64),(R u1 Z14 1)⟩,⟨Z883,(R Z4779 u8 8),Z883,Z883⟩,⟨Z1789,Z5302,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z5788,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3816,(R Z7325 u44 44),(R Z190 u84 84)⟩,⟨(R u24 Z1155 24),(R Z4866 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1990,(R (R Z5411 u20 20) u84 84),Z1990,Z1990⟩,⟨(R u120 Z2818 120),Z6060,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u80 Z390 80),Z4187,(R Z7790 u64 64),(R u80 Z390 80)⟩,⟨Z1370,Z5118,Z1370,Z1370⟩,⟨Z2217,Z5532,Z2217,Z2217⟩,⟨(R Z3046 u124 124),(R Z6292 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4447,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1506 29),Z5220,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),Z5654,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3337,Z6590,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R Z6863 u44 44),(R u1 Z38 1)⟩,⟨(R Z960 u20 20),(R Z4799 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1844 u34 34) u44 44),(R (R Z5328 u20 20) u84 84),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u113 Z2617 113),Z5845,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3878,(R Z7532 u44 44),(R Z268 u8 8)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5059,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2069,Z5441,Z2069,Z2069⟩,⟨(R u120 Z2887 120),Z6096,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z465,Z4251,(R Z7821 u44 44),Z465⟩,⟨Z1406,Z5139,Z1406,Z1406⟩,⟨Z2241,Z5554,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6388,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4531,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),Z5238,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5691,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3417,Z6616,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R Z7016 u44 44),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R (R Z4818 u8 8) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1862,(R (R Z5351 u20 20) u84 84),Z1862,Z1862⟩,⟨Z2734,Z5976,Z2734,Z2734⟩⟩,⟨⟨Z295,(R Z3991 u8 8),(R Z7612 u44 44),Z295⟩,⟨Z1310,(R (R Z5077 u20 20) u84 84),Z1310,Z1310⟩,⟨(R u109 Z2116 109),(R Z5465 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),Z6148,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z505,(R (R Z4306 u20 20) u84 84),Z505,Z505⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5167 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5592,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R Z3234 u64 64),Z6432,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4651,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z5258,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2502 49),Z5720,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3464,(R (R Z6651 u44 44) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R Z7154 u44 44),(R u65 Z129 65)⟩,⟨Z1128,(R Z4840 u8 8),Z1128,Z1128⟩,⟨(R u98 Z1951 98),(R (R Z5377 u20 20) u84 84),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u120 Z2776 120),Z6018,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z331,(R Z4031 u8 8),(R Z7722 u64 64),Z331⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨(R u98 Z2176 98),Z5510,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2998 u124 124),Z6216,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4373,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z5620,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3305 120),Z6520,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4758 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u98 Z1755 98),Z5278,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2529 49),Z5746,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,Z6681,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z6774,(R u65 Z20 65)⟩,⟨(R Z906 u20 20),(R (R (R Z4785 u8 8) u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5314 u20 20) u84 84),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z5801,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R Z7376 u64 64),(R u65 Z221 65)⟩,⟨Z1186,(R Z4874 u8 8),Z1186,Z1186⟩,⟨Z1999,Z5420,Z1999,Z1999⟩,⟨Z2831,Z6072,Z2831,Z2831⟩⟩,⟨⟨Z406,Z4199,(R Z7799 u44 44),Z406⟩,⟨Z1383,Z5125,Z1383,Z1383⟩,⟨Z2225,Z5536,Z2225,Z2225⟩,⟨(R Z3050 u124 124),Z6366,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u76 Z601 76),Z4471,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1510 29),Z5224,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),Z5658,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3352,(R Z6598 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,Z6875,(R u65 Z62 65)⟩,⟨Z982,(R Z4803 u8 8),Z982,Z982⟩,⟨(R u98 Z1848 98),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u120 Z2660 120),Z5856,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z281,Z3882,Z7541,Z281⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5063,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z2074,Z5449,Z2074,Z2074⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6108,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z478,(R (R Z4262 u20 20) u84 84),(R Z7830 u44 44),Z478⟩,⟨Z1410,Z5143,Z1410,Z1410⟩,⟨Z2273,Z5567,Z2273,Z2273⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6398 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4547,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5242,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2477 80),Z5701,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3424,Z6624,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R (R Z7021 u44 44) u64 64),(R u1 Z101 1)⟩,⟨Z1091,(R Z4824 u8 8),Z1091,Z1091⟩,⟨(R u45 Z1873 45),(R (R Z5356 u20 20) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2757 u56 56),Z5994,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z299,(R Z3999 u8 8),Z7625,Z299⟩,⟨Z1322,(R (R Z5081 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2136,Z5479,Z2136,Z2136⟩,⟨Z2965,Z6158,Z2965,Z2965⟩⟩,⟨⟨Z525,Z4313,Z525,Z525⟩,⟨(R u29 Z1472 29),Z5178,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z5599,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3243,Z6442,Z3243,Z3243⟩⟩,⟨⟨Z750,Z4687,Z750,Z750⟩,⟨(R u24 Z1611 24),Z5262,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2508 113),(R Z5726 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z6658,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3764,Z7207,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1141,(R Z4847 u8 8),Z1141,Z1141⟩,⟨(R u98 Z1962 98),(R (R Z5385 u20 20) u84 84),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2780,(R Z6026 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z343,(R (R Z4126 u20 20) u84 84),(R Z7732 u64 64),Z343⟩,⟨Z1351,Z5102,Z1351,Z1351⟩,⟨(R u98 Z2180 98),Z5514,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u60 Z3006 60),(R Z6232 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4391 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),(R (R Z5206 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R Z5626 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,(R Z6531 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4766 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5284,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2550 113),Z5756,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3550,(R Z6686 u64 64),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R Z6698 u64 64),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4771 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R Z5291 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z5766 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3793,(R Z7273 u44 44),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1146,(R Z4852 u8 8),Z1146,Z1146⟩,⟨(R u98 Z1969 98),(R (R (R Z5396 u20 20) u84 84) u103 103),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2807,Z6036,Z2807,Z2807⟩⟩,⟨⟨(R Z351 u103 103),Z4146,(R Z7776 u44 44),(R Z351 u103 103)⟩,⟨Z1357,(R Z5107 u103 103),Z1357,Z1357⟩,⟨Z2203,Z5521,Z2203,Z2203⟩,⟨Z3037,Z6260,Z3037,Z3037⟩⟩,⟨⟨Z555,Z4417,Z555,Z555⟩,⟨(R u93 Z1499 93),Z5211,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z5633,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3325,(R Z6576 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,Z6848,(R u65 Z26 65)⟩,⟨(R Z930 u84 84),(R (R (R Z4790 u8 8) u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1818,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z5818 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3866,Z7390,Z244⟩,⟨(R Z1195 u88 88),(R (R Z4882 u8 8) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2032,Z5430,Z2032,Z2032⟩,⟨(R u120 Z2871 120),Z6082,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4210,Z7810,(R u1 Z421 1)⟩,⟨Z1395,(R Z5130 u103 103),Z1395,Z1395⟩,⟨Z2233,(R Z5543 u103 103),Z2233,Z2233⟩,⟨(R u60 Z3067 60),(R Z6375 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4507,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1532 93),Z5229,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z5670,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3373,(R Z6604 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3691,(R Z6910 u44 44),(R u98 (R u65 Z68 65) 98)⟩,⟨Z988,(R Z4811 u8 8),Z988,Z988⟩,⟨(R u98 Z1855 98),(R (R Z5340 u20 20) u84 84),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2694 49),Z5956,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z288,(R Z3979 u8 8),(R Z7546 u44 44),Z288⟩,⟨(R u93 Z1286 93),Z5068,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R Z5456 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),Z6134,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4270 u20 20) u84 84),(R Z7842 u64 64),(R u76 Z497 76)⟩,⟨(R u60 Z1417 60),Z5152,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u76 Z2283 76),Z5579,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3206,Z6418,Z3206,Z3206⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4587,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1569 29),Z5249,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2482,Z5711,Z2482,Z2482⟩,⟨Z3454,(R Z6634 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7127 u64 64),(R u65 Z116 65)⟩,⟨Z1105,(R Z4829 u8 8),Z1105,Z1105⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5363 u20 20) u84 84),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2769,(R Z6004 u44 44),Z2769,Z2769⟩⟩,⟨⟨Z318,(R Z4007 u8 8),(R Z7705 u44 44),Z318⟩,⟨Z1335,Z5089,Z1335,Z1335⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z5487 u103 103),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z2990,Z6178,Z2990,Z2990⟩⟩,⟨⟨(R Z534 u12 12),(R Z4339 u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1483 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z5606,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,Z6504,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4751 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5269 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z5733,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,Z6668,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3570,(R Z6706 u64 64),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4775 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1783,Z5297,Z1783,Z1783⟩,⟨Z2575,Z5774,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z178 76),Z3800,(R Z7291 u64 64),(R u76 Z178 76)⟩,⟨(R u24 Z1151 24),(R (R Z4860 u8 8) u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1984,(R (R Z5403 u20 20) u84 84),Z1984,Z1984⟩,⟨(R Z2812 u56 56),Z6050,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z383,Z4167,(R (R Z7781 u44 44) u64 64),Z383⟩,⟨Z1363,Z5114,Z1363,Z1363⟩,⟨(R Z2211 u44 44),Z5527,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3043,Z6274,Z3043,Z3043⟩⟩,⟨⟨Z564,Z4433,Z564,Z564⟩,⟨(R u29 Z1503 29),Z5215,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2384 45),Z5646,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3331,Z6584,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z6858,Z35⟩,⟨Z936,(R (R (R Z4794 u8 8) u20 20) u84 84),Z936,Z936⟩,⟨Z1837,(R (R Z5325 u20 20) u84 84),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z5831 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z264,Z3875,(R Z7500 u64 64),Z264⟩,⟨(R Z1199 u88 88),(R Z4903 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5435 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2878 120),Z6090,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4231,(R Z7818 u44 44),(R u65 Z447 65)⟩,⟨Z1402,Z5136,Z1402,Z1402⟩,⟨Z2238,Z5550,Z2238,Z2238⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6382,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4523 u103 103),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1536 93),Z5235,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z5682 u103 103),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3384,Z6612,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R Z6985 u44 44),Z88⟩,⟨Z1065,(R Z4815 u8 8),Z1065,Z1065⟩,⟨(R u98 Z1859 98),(R (R Z5345 u20 20) u84 84),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2719 113),Z5966,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,(R (R (R Z3987 u8 8) u20 20) u84 84),(R Z7581 u44 44),Z292⟩,⟨Z1304,(R (R Z5074 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2107,Z5462,Z2107,Z2107⟩,⟨Z2946,(R Z6142 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4282 u20 20) u84 84) u103 103),(R Z7852 u64 64),(R u76 Z501 76)⟩,⟨(R u76 Z1442 76),Z5163,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2305 45),Z5588,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3211,Z6426,Z3211,Z3211⟩⟩,⟨⟨Z722,(R Z4627 u103 103),Z722,Z722⟩,⟨(R u93 Z1590 93),Z5253,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),(R Z5717 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,(R Z6646 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7151 u64 64),(R u65 Z126 65)⟩,⟨Z1114,(R Z4837 u8 8),Z1114,Z1114⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5371 u20 20) u84 84),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u120 Z2773 120),Z6012,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4019 u8 8) u103 103),(R Z7715 u44 44),(R Z324 u8 8)⟩,⟨Z1343,Z5093,Z1343,Z1343⟩,⟨(R u98 Z2171 98),Z5502,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z2994 u124 124),(R Z6208 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4361,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1487 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5615,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u120 Z3298 120),Z6514,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4755 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u98 Z1751 98),Z5275,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2524 49),Z5741,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,Z6676,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z6724 u44 44),(R u1 Z16 1)⟩,⟨Z902,(R Z4782 u8 8),Z902,Z902⟩,⟨Z1799,Z5306,Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R Z5794 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3818,(R Z7346 u44 44),Z194⟩,⟨(R u24 Z1158 24),(R Z4867 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1993,(R (R Z5417 u20 20) u84 84),Z1993,Z1993⟩,⟨(R u120 Z2820 120),Z6066,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4190 u20 20) u84 84),(R Z7796 u64 64),(R u80 Z394 80)⟩,⟨Z1376,(R Z5119 u103 103),Z1376,Z1376⟩,⟨Z2220,Z5533,Z2220,Z2220⟩,⟨(R Z3047 u124 124),Z6350,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4463,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1507 29),Z5221,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),(R Z5655 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,Z6592,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R Z6864 u44 44),(R u1 Z40 1)⟩,⟨Z979,(R Z4800 u8 8),Z979,Z979⟩,⟨(R u98 Z1845 98),(R (R Z5329 u20 20) u84 84),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2626,Z5846,Z2626,Z2626⟩⟩,⟨⟨(R Z270 u8 8),Z3879,(R Z7538 u64 64),(R Z270 u8 8)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5060,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u120 Z2070 120),Z5442,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6098 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z466,(R (R Z4254 u20 20) u84 84),(R (R Z7822 u44 44) u64 64),Z466⟩,⟨Z1407,(R Z5140 u103 103),Z1407,Z1407⟩,⟨Z2269,Z5558,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6390,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4535,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5239 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5692,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3418,Z6618,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R Z7017 u44 44),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R Z4819 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,(R (R Z5352 u20 20) u84 84),Z1864,Z1864⟩,⟨Z2742,Z5978,Z2742,Z2742⟩⟩,⟨⟨Z296,(R Z3994 u8 8),(R Z7613 u44 44),Z296⟩,⟨Z1311,(R (R Z5078 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z5468,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),Z6150,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z510,(R (R Z4307 u20 20) u84 84),Z510,Z510⟩,⟨(R u29 Z1468 29),(R Z5170 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z5593,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3235 u64 64),Z6434,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4667,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1594 93),Z5259,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z5723,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R (R Z6652 u44 44) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z7165,(R u65 Z130 65)⟩,⟨Z1138,(R (R Z4841 u8 8) u103 103),Z1138,Z1138⟩,⟨(R u98 Z1956 98),(R (R Z5380 u20 20) u84 84),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2777,Z6020,Z2777,Z2777⟩⟩,⟨⟨Z332,(R Z4043 u8 8),Z7725,Z332⟩,⟨Z1348,Z5097,Z1348,Z1348⟩,⟨(R u98 Z2177 98),Z5511,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2999,Z6218,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z544 76),Z4377,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1491 93),(R (R Z5201 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z5623,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3310 120),Z6524,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4759 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u98 Z1756 98),Z5279,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2531 49),Z5752,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3545,Z6682,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z6798,(R u65 Z21 65)⟩,⟨(R Z907 u20 20),(R (R (R Z4786 u8 8) u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5315 u20 20) u84 84),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),Z5802,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7377 u44 44),(R u65 Z226 65)⟩,⟨Z1187,(R Z4875 u8 8),Z1187,Z1187⟩,⟨Z2001,Z5422,Z2001,Z2001⟩,⟨(R Z2839 u103 103),(R Z6074 u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4201,(R Z7800 u44 44),(R u1 Z408 1)⟩,⟨Z1388,Z5126,Z1388,Z1388⟩,⟨Z2229,Z5537,Z2229,Z2229⟩,⟨Z3051,Z6368,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4487,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1527 93),Z5225,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z5661,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3353,(R Z6599 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,Z6876,(R u65 Z64 65)⟩,⟨(R Z983 u84 84),(R Z4804 u8 8),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1849,(R (R Z5334 u20 20) u84 84),Z1849,Z1849⟩,⟨(R u120 Z2666 120),Z5868,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z283,Z3883,Z7542,Z283⟩,⟨Z1254,Z5064,Z1254,Z1254⟩,⟨(R u120 Z2075 120),Z5452,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6114,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4263 u20 20) u84 84),(R (R Z7831 u44 44) u64 64),(R Z483 u12 12)⟩,⟨Z1411,Z5146,Z1411,Z1411⟩,⟨(R u76 Z2275 76),Z5570,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3183 u46 46),(R Z6400 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4549,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5245,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2478,Z5707,Z2478,Z2478⟩,⟨Z3427,(R Z6626 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,Z7029,(R u1 Z102 1)⟩,⟨Z1095,(R Z4825 u8 8),Z1095,Z1095⟩,⟨(R u45 Z1885 45),(R (R Z5357 u20 20) u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2762 120),Z5996,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z300,(R Z4001 u8 8),(R Z7629 u64 64),Z300⟩,⟨Z1323,(R (R Z5083 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2146,(R Z5481 u103 103),Z2146,Z2146⟩,⟨Z2978,Z6162,Z2978,Z2978⟩⟩,⟨⟨Z528,Z4314,Z528,Z528⟩,⟨(R u29 Z1473 29),Z5181,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R Z5600 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3258,Z6444,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z755 80),Z4691,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5263,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z5727 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,Z6660,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3765,(R Z7220 u44 44),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1142 u88 88),(R Z4848 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1963 98),(R (R Z5389 u20 20) u84 84),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2785,(R Z6027 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z347,Z4133,(R Z7769 u44 44),Z347⟩,⟨Z1353,Z5103,Z1353,Z1353⟩,⟨Z2181,Z5515,Z2181,Z2181⟩,⟨(R u60 Z3009 60),Z6238,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z548 76),Z4401,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1495 93),(R (R Z5207 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R Z5627 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,(R Z6532 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4767 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5285 u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z5760,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3553,Z6690,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R Z6700 u64 64),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4772 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5292,Z1770,Z1770⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z5767 u103 103),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3794,(R Z7275 u44 44),(R u76 Z172 76)⟩,⟨(R Z1147 u88 88),(R Z4857 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,(R (R Z5398 u20 20) u84 84),Z1974,Z1974⟩,⟨(R Z2809 u56 56),Z6038,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4147,(R Z7777 u44 44),(R Z352 u103 103)⟩,⟨Z1358,Z5109,Z1358,Z1358⟩,⟨Z2205,(R Z5524 u103 103),Z2205,Z2205⟩,⟨Z3038,Z6262,Z3038,Z3038⟩⟩,⟨⟨Z556,Z4423,Z556,Z556⟩,⟨Z1500,Z5212,Z1500,Z1500⟩,⟨Z2381,Z5638,Z2381,Z2381⟩,⟨Z3326,Z6578,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R Z6849 u44 44),(R u65 Z28 65)⟩,⟨(R Z932 u84 84),(R (R (R (R Z4791 u8 8) u20 20) u84 84) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1824,(R (R Z5320 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z5823 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3868,Z7493,Z247⟩,⟨(R Z1196 u88 88),(R Z4887 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2035,Z5431,Z2035,Z2035⟩,⟨(R u120 Z2872 120),Z6084,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4211,(R Z7811 u64 64),(R u65 Z440 65)⟩,⟨Z1396,Z5131,Z1396,Z1396⟩,⟨Z2235,Z5544,Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6376 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4511,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1533 93),Z5230,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z5671,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,Z6606,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R Z6925 u44 44),(R u65 Z69 65)⟩,⟨Z1042,(R Z4812 u8 8),Z1042,Z1042⟩,⟨(R u98 Z1856 98),(R (R Z5341 u20 20) u84 84),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2708 113),Z5958,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,(R Z3983 u8 8),(R Z7547 u44 44),Z289⟩,⟨(R u93 Z1287 93),Z5071,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2089 45),Z5457,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2933 113),Z6136,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4271 u20 20) u84 84),Z7844,(R u76 Z498 76)⟩,⟨(R u60 Z1420 60),Z5156,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u76 Z2286 76),Z5580,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3207,Z6420,Z3207,Z3207⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4599,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1580 93),(R Z5250 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z5712,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,(R Z6636 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z7138 u44 44),(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),(R (R Z4830 u8 8) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1924,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1924,Z1924⟩,⟨Z2770,Z6006,Z2770,Z2770⟩⟩,⟨⟨Z320,(R Z4011 u8 8),(R Z7711 u64 64),Z320⟩,⟨Z1337,Z5090,Z1337,Z1337⟩,⟨(R u98 Z2164 98),Z5489,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2991,Z6180,Z2991,Z2991⟩⟩,⟨⟨(R Z535 u12 12),Z4343,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5607,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3292 120),(R Z6508 u44 44),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4752 u8 8) u20 20) u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5270,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5736,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3501,(R Z6670 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z6708 u64 64),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4776 u8 8) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1787,Z5298,Z1787,Z1787⟩,⟨(R u49 Z2576 49),Z5777,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3810,Z7312,(R u76 Z182 76)⟩,⟨(R u24 Z1152 24),(R Z4861 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1987,(R (R Z5407 u20 20) u84 84),Z1987,Z1987⟩,⟨(R u120 Z2815 120),Z6052,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u80 Z384 80),Z4171,(R Z7786 u64 64),(R u80 Z384 80)⟩,⟨Z1368,Z5115,Z1368,Z1368⟩,⟨(R Z2212 u44 44),Z5530,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3044,Z6278,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4439 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1504 29),Z5216,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),Z5652,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,Z6586,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z6859,(R u1 Z36 1)⟩,⟨(R Z957 u20 20),(R (R (R Z4797 u8 8) u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R Z5326 u20 20) u84 84),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u113 Z2615 113),(R Z5837 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z265,Z3876,Z7514,Z265⟩,⟨Z1200,(R (R Z5057 u20 20) u84 84),Z1200,Z1200⟩,⟨Z2067,Z5436,Z2067,Z2067⟩,⟨(R u120 Z2880 120),Z6092,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z455,Z4247,(R Z7819 u44 44),Z455⟩,⟨Z1403,Z5137,Z1403,Z1403⟩,⟨Z2239,(R Z5551 u103 103),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6384,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z615 76),Z4527,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1552,Z5236,Z1552,Z1552⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z5685 u103 103),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3385,Z6614,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R Z7009 u44 44),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R Z4816 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1860 98),(R (R Z5347 u20 20) u84 84),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2720 113),Z5968,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,(R Z3989 u8 8),(R Z7598 u44 44),Z293⟩,⟨Z1307,(R (R Z5075 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z5463,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2947 60),(R Z6144 u44 44),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z503,(R (R Z4293 u20 20) u84 84),Z503,Z503⟩,⟨(R u76 Z1445 76),Z5164,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2306 45),Z5589,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3232 u64 64),Z6428,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,(R Z4643 u103 103),Z724,Z724⟩,⟨(R u93 Z1591 93),Z5256,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z5718,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3462,(R Z6648 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7152 u44 44),(R u65 Z127 65)⟩,⟨Z1120,(R Z4838 u8 8),Z1120,Z1120⟩,⟨(R (R Z1946 u34 34) u46 46),(R (R Z5372 u20 20) u84 84),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u120 Z2774 120),Z6014,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4023 u8 8),(R Z7716 u44 44),(R Z325 u8 8)⟩,⟨Z1344,(R Z5094 u103 103),Z1344,Z1344⟩,⟨(R u98 Z2173 98),Z5508,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R Z2995 u124 124),Z6210,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4365,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1488 93),(R (R Z5198 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5618,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3299 120),Z6516,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 Z812 80),(R Z4756 u8 8),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u98 Z1752 98),Z5276,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2526 49),Z5742,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3521,Z6678,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z6726,(R u1 Z18 1)⟩,⟨(R Z904 u20 20),(R Z4783 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1800,Z5312,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R Z5795 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R Z7363 u44 44),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z4868 u8 8) u103 103),Z1161,Z1161⟩,⟨Z1996,Z5418,Z1996,Z1996⟩,⟨(R u120 Z2822 120),Z6068,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u80 Z397 80),Z4197,(R Z7797 u44 44),(R u80 Z397 80)⟩,⟨Z1380,Z5120,Z1380,Z1380⟩,⟨Z2223,(R Z5534 u103 103),Z2223,Z2223⟩,⟨(R Z3048 u124 124),Z6352,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4467,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u29 Z1508 29),Z5222,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z5656,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3341,Z6594,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R (R Z6868 u44 44) u64 64),(R u1 Z41 1)⟩,⟨Z980,(R Z4801 u8 8),Z980,Z980⟩,⟨(R u98 Z1846 98),(R (R Z5330 u20 20) u84 84),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2628,Z5852,Z2628,Z2628⟩⟩,⟨⟨Z276,Z3880,(R Z7539 u44 44),Z276⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5061,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u120 Z2072 120),Z5443,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6102,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z476,(R (R Z4258 u20 20) u84 84),(R Z7825 u44 44),Z476⟩,⟨Z1408,Z5141,Z1408,Z1408⟩,⟨Z2270,(R Z5561 u103 103),Z2270,Z2270⟩,⟨Z3158,Z6392,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4545,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),Z5240,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2471 80),Z5693,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3420,Z6620,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R Z7019 u44 44),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R Z4820 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1869,(R (R Z5353 u20 20) u84 84),Z1869,Z1869⟩,⟨Z2751,Z5980,Z2751,Z2751⟩⟩,⟨⟨Z297,(R Z3995 u8 8),(R Z7614 u44 44),Z297⟩,⟨Z1317,(R (R Z5079 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u109 Z2122 109),(R Z5473 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),Z6154,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,(R (R Z4309 u20 20) u84 84),Z512,Z512⟩,⟨(R u29 Z1469 29),(R Z5171 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z5596,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,Z6436,Z3237,Z3237⟩⟩,⟨⟨(R Z747 u16 16),Z4671,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5260 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z5724,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z6654,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3762,(R Z7169 u64 64),Z139⟩,⟨Z1139,(R Z4842 u8 8),Z1139,Z1139⟩,⟨(R u98 Z1957 98),(R (R Z5381 u20 20) u84 84),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2778,Z6022,Z2778,Z2778⟩⟩,⟨⟨Z334,(R Z4047 u8 8),(R Z7729 u64 64),Z334⟩,⟨Z1349,Z5100,Z1349,Z1349⟩,⟨Z2178,Z5512,Z2178,Z2178⟩,⟨(R u60 Z3000 60),Z6224,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u76 Z545 76),Z4385,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1492 93),(R (R Z5202 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z5624,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3313 u124 124),Z6526,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4760 u8 8) u103 103),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u98 Z1757 98),Z5280,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2548 u34 34),(R Z5753 u103 103),(R Z2548 u34 34),(R Z2548 u34 34)⟩,⟨Z3546,Z6683,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z6801,(R u65 Z22 65)⟩,⟨Z926,(R (R (R Z4787 u8 8) u20 20) u84 84),Z926,Z926⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5316 u20 20) u84 84),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z5805,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z7378 u44 44),(R u65 Z227 65)⟩,⟨Z1190,(R (R Z4876 u8 8) u103 103),Z1190,Z1190⟩,⟨Z2003,(R Z5423 u103 103),Z2003,Z2003⟩,⟨(R u120 Z2867 120),(R Z6076 u44 44),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4203,(R Z7801 u44 44),(R u1 Z414 1)⟩,⟨Z1390,Z5127,Z1390,Z1390⟩,⟨Z2230,Z5540,Z2230,Z2230⟩,⟨(R u60 Z3054 60),Z6370,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4491,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1528 93),Z5226,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z5662,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3355,(R Z6600 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3684,(R Z6877 u64 64),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z984 u84 84),(R (R Z4805 u8 8) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1850,(R (R Z5335 u20 20) u84 84),Z1850,Z1850⟩,⟨(R (R Z2678 u84 84) u124 124),Z5875,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z285,Z3884,Z7543,Z285⟩,⟨(R u29 Z1255 29),(R Z5065 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2076 120),Z5453,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u49 Z2907 49),Z6116,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4265 u20 20) u84 84),(R (R Z7832 u44 44) u64 64),(R u76 Z488 76)⟩,⟨Z1412,Z5147,Z1412,Z1412⟩,⟨(R u76 Z2277 76),Z5571,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3195,Z6408,Z3195,Z3195⟩⟩,⟨⟨Z671,Z4550,Z671,Z671⟩,⟨(R u29 Z1566 29),Z5246,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2479 80),Z5708,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3428,(R Z6627 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,Z7087,(R u1 Z103 1)⟩,⟨(R u24 Z1096 24),(R Z4826 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1905 109),(R (R Z5358 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2763 120),Z5998,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z314,(R Z4003 u8 8),(R Z7698 u44 44),Z314⟩,⟨Z1327,(R (R Z5086 u20 20) u84 84),Z1327,Z1327⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),(R Z5482 u103 103),(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z2979,Z6164,Z2979,Z2979⟩⟩,⟨⟨Z530,Z4315,Z530,Z530⟩,⟨(R u29 Z1475 29),Z5182,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z5601,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3259,(R Z6448 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z758 80),Z4703,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1651 80),Z5266,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2512 113),(R Z5730 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,Z6662,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3767,(R Z7241 u44 44),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1143 u88 88),(R Z4849 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1966,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1966,Z1966⟩,⟨Z2787,(R Z6028 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z348 u103 103),Z4135,Z7771,(R Z348 u103 103)⟩,⟨Z1354,Z5104,Z1354,Z1354⟩,⟨(R u98 Z2182 98),Z5516,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3011,Z6242,Z3011,Z3011⟩⟩,⟨⟨Z550,Z4403,Z550,Z550⟩,⟨(R u93 Z1496 93),Z5208,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R Z5630 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,Z6570,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z4768 u8 8) u20 20) u84 84),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5286 u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2552 113),(R Z5761 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3555,Z6692,Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40946 ok40946)
