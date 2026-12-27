import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s39152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 828752501791981604) (lf 57349)) (node (lf 8412490009117514285188) (lf 954868679756505152) (lf 1107986671322300472) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 1008892084881047580) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 7527091336166825705524) (lf 7449927719) (lf 7449927719))) (node (node (lf 7305658333200028598407) (lf 3441023) (lf 138004682096708) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 819740903752515612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806795) (lf 900825483422728222) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773452463) (lf 7896107289032050409536) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43433863667727) (lf 864780749122306076) (lf 6789032397843495747592) (lf 43433863667727)) (node (lf 31339772796951) (lf 954862086713409588) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003799) (lf 1144014372185554998) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913337) (lf 129752774959212) (lf 7986913337) (lf 7986913337))) (node (node (lf 14429905047) (lf 16913031336) (lf 8707800029585975410702) (lf 14429905047)) (node (lf 2056347) (lf 1008898685977493532) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 1135019267826745388) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 1130494775464869902) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3539279) (lf 1130537657895387172) (lf 1138823)) (node (lf 127005875364007) (lf 963880277192015939) (lf 1153056756886061112) (lf 127005875364007)) (node (lf 4899528713) (lf 100066832859166) (lf 4899528713) (lf 4899528713)) (node (lf 1621353597059760200) (lf 7896107282434980642868) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13490004101) (lf 107213927612460) (lf 1098987171132375110) (lf 13490004101)) (node (lf 131403384938639) (lf 112159850332190) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 1008918473160097822) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753462165712) (lf 8265096213702441074752) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 9731956873) (lf 138548934631452) (lf 8707800026287440527368) (lf 9731956873)) (node (lf 135802102669479) (lf 1008911879311720512) (lf 135802102669479) (lf 135802102669479)) (node (lf 712777) (lf 123156577386574) (lf 712777) (lf 712777)) (node (lf 141304224719085) (lf 891797947497889800) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253979) (lf 963877534184423468) (lf 9003056024455457079316) (lf 253979)) (node (lf 16980091053) (lf 7084333436405832597532) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 7527082325669036064814) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 1130538755930636302) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 1130534359494672422) (lf 4630618117)) (node (lf 828755251310133384) (lf 138552155930691) (lf 140753863868484) (lf 828755251310133384)) (node (lf 127557309112518) (lf 963864884028997662) (lf 127557309112518) (lf 127557309112518)) (node (lf 16980484331) (lf 1135023666410192948) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740957888523) (lf 112161125957708) (lf 1062977065811017832) (lf 24740957888523)) (node (lf 12282405043) (lf 117659019640918) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 139654889193502) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 138551887511624) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004465171) (lf 112163272884254) (lf 8707610877302113878028) (lf 29139004465171)) (node (lf 106115288719541) (lf 117657408553038) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 8264925065921484406828) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 698136016963354636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286289) (lf 138550143377454) (lf 828752495953510436) (lf 1286289)) (node (lf 17114325175) (lf 1135006072613273628) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 7822284274044454305838) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 1062934734143586324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1071957876786708536) (lf 1543626759)) (node (lf 3020251149) (lf 1008923970718318659) (lf 1153056760107286632) (lf 3020251149)) (node (lf 59928820162629) (lf 900818886352863262) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 8265042165009354391606) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552868493) (lf 139648916652158) (lf 1108015261108060268) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 810743600102408238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 963865989043896366) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 9371954907919625748556) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626117) (lf 94569275613228) (lf 8707800028486463782924) (lf 99516339626117)) (node (lf 417835) (lf 783712100156686364) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 864785691690139692) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 1130531059214909452) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 900827140072210486) (lf 9003074047650059616292) (lf 1351717)) (node (lf 1728707) (lf 9371810766343270563868) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1135019267960963118) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 891797948437413910) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 891802896575283236) (lf 155655)) (node (lf 10846928735012479320070) (lf 1008911876090257472) (lf 8560226100085774745656) (lf 10846928735012479320070)) (node (lf 1035937878814244998) (lf 8265096193911231774748) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 8264961099116549947444) (lf 16040927463) (lf 16040927463))) (node (node (lf 1188989884648439812) (lf 89620667826204) (lf 138005219033156) (lf 1188989884648439812)) (node (lf 3154468903) (lf 85771571281948) (lf 3154468903) (lf 3154468903)) (node (lf 61028331806735) (lf 963875879145439262) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960209) (lf 918839882334961728) (lf 16040960209) (lf 16040960209))) (node (node (lf 9961593105864873598982) (lf 918820090991370268) (lf 828737102790721544) (lf 9961593105864873598982)) (node (lf 30239992635415) (lf 900819990696493110) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 109962437705800) (lf 122609976533143) (lf 122609976533143)) (node (lf 958569) (lf 698136016694919176) (lf 958569) (lf 958569))) (node (node (lf 10134659209) (lf 878297596391964716) (lf 7674584206371291693076) (lf 10134659209)) (node (lf 4362575901) (lf 6641602571436743295004) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1008900880974069804) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 891797947900542990) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3195219) (lf 1130504672680280102) (lf 1204363)) (node (lf 8486322021408760414342) (lf 138551888470088) (lf 140750776483908) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 116559507521566) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241449) (lf 7822338320538517733428) (lf 15638241449) (lf 15638241449))) (node (node (lf 110512261177481) (lf 98966986424372) (lf 140750777180230) (lf 110512261177481)) (node (lf 1071952929991475342) (lf 123154966773790) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513254010252525640) (lf 117653516173342) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7986896979) (lf 1135024766727143488) (lf 7986896979) (lf 7986896979))) (node (node (lf 114908697043081) (lf 11275624478) (lf 9003074032256896827400) (lf 114908697043081)) (node (lf 135801968320663) (lf 109960827093064) (lf 135801968320663) (lf 135801968320663)) (node (lf 794697) (lf 1144030864859971668) (lf 794697) (lf 794697)) (node (lf 9445872513900345131196) (lf 1044920334828765192) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 138550009159724) (lf 1153055654958497812) (lf 1286173)) (node (lf 4362592287) (lf 7822203199355556839452) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 8264952088618760306734) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 738675560972320788) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 1130538757541249062) (lf 9463472261)) (node (lf 1044936279962468488) (lf 16912072771) (lf 1153035867104346182) (lf 1044936279962468488)) (node (lf 1044949476249747592) (lf 810743593928343582) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 9371954894725486215220) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 13087408206) (lf 1099005862830047336) (lf 42334217805837)) (node (lf 16308953267) (lf 783720902826508332) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 900814494748966956) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 1135024767264014408) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182836931262867980292) (lf 116553870237726) (lf 8707691942095406694412) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 963886878154211412) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 7527082324569524437036) (lf 2056403) (lf 2056403)) (node (lf 141304359002337) (lf 1130485979237498892) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1581201) (lf 878301994975412276) (lf 9076626836764408348708) (lf 1581201)) (node (lf 1441187619047702584) (lf 819740899323330588) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 9371810776238875213870) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 1098963531162615828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 140749837656120) (lf 4764917767)) (node (lf 7315234829) (lf 138552827994198) (lf 1153056760912593012) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 963869282075574302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438094895) (lf 8265060179407863906358) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552966797) (lf 85766403506204) (lf 140754334613612) (lf 112711552966797)) (node (lf 101716973625493) (lf 918829991159496750) (lf 101716973625493) (lf 101716973625493)) (node (lf 120960574963860) (lf 900818892795478068) (lf 120960574963860) (lf 120960574963860)) (node (lf 140204310323415) (lf 1144030862041055310) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1237015) (lf 107214062026798) (lf 9003074034455920082956) (lf 1237015)) (node (lf 1548459) (lf 900805692213149724) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1135012670756880428) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 1130534357749841932) (lf 3293443) (lf 3293443))) (node (node (lf 10773348927598900822020) (lf 963870381587324982) (lf 1044926379994939430) (lf 10773348927598900822020)) (node (lf 46734412128261) (lf 7896107269240841109532) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 138550142681134) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 1044920335768289302) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 936838890701586468) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1144019866924638272) (lf 9003056044246666379320) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 1135024764311224348) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 7527136372163099492404) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731907719) (lf 9664225310) (lf 936857584546742342) (lf 9731907719)) (node (lf 7449468943) (lf 138548935262236) (lf 7449468943) (lf 7449468943)) (node (lf 61029271330887) (lf 918844280247222302) (lf 61029271330887) (lf 61029271330887)) (node (lf 17248919785) (lf 1135019269168922688) (lf 17248919785) (lf 17248919785))) (node (node (lf 79174434898054) (lf 954848888547205148) (lf 936823494653018120) (lf 79174434898054)) (node (lf 93694038668630720082395158) (lf 963870385479794742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 138551888248904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693418338862825528) (lf 738675560167014408) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12416376969) (lf 900814494413422636) (lf 7674674278363839266836) (lf 12416376969)) (node (lf 12953559221) (lf 774704903049543708) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1135023665873322028) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293461) (lf 1130531059349127182) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 1130512369261789222) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 112161125417036) (lf 140751447654468) (lf 128104447402149)) (node (lf 7047094345) (lf 783720896249823262) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 9371864822732938641460) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 107214598701110) (lf 1062963871671484496) (lf 1006739467)) (node (lf 4362461229) (lf 95668787085358) (lf 4362461229) (lf 4362461229)) (node (lf 15101206733) (lf 963886874261880862) (lf 15101206733) (lf 15101206733)) (node (lf 16443662515) (lf 1144052856703139904) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 100066497314846) (lf 7305550241306580729868) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1144024266179592264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 138553498861664) (lf 1007691) (lf 1007691)) (node (lf 2089087) (lf 1071941932593037320) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663780156267462668) (lf 900827139535339566) (lf 828744799372115990) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 9371729701549977747484) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 819750794927980590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 85222083821588) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 138001057873976) (lf 11074117765)) (node (lf 11745468587) (lf 1008922875703066708) (lf 9003056057440805912656) (lf 11745468587)) (node (lf 5302214667) (lf 95662746484766) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 864791189248278582) (lf 15906676909) (lf 15906676909))) (node (node (lf 112709673787531) (lf 117658684096598) (lf 1130538761970434152) (lf 112709673787531)) (node (lf 31339638579237) (lf 900814493138354220) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 963864889532268588) (lf 16309182611) (lf 16309182611)) (node (lf 1103514964915290292) (lf 954875276826361932) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14295408787) (lf 123156241842206) (lf 1044912086343778316) (lf 14295408787)) (node (lf 12416622761) (lf 1008923973939626070) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956932425629850) (lf 1135006073687015468) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358772929) (lf 1130494775330652172) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 303139) (lf 954862087988478004) (lf 8560181053094384680996) (lf 303139)) (node (lf 17248559289) (lf 1135007172124917788) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 7896107279136445759534) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 140747891441684) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 114359611818052) (lf 11208302727)) (node (lf 130303739125925) (lf 139654889496702) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 900819985864507422) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538449985582) (lf 1135023666544410678) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7527046286980976582794) (lf 878296495806578716) (lf 1130538762373087342) (lf 7527046286980976582794)) (node (lf 134702322458773) (lf 1008901983707070510) (lf 134702322458773) (lf 134702322458773)) (node (lf 134155184283796) (lf 1008905283852566580) (lf 134155184283796) (lf 134155184283796)) (node (lf 1144050111280365782) (lf 1135024768069320788) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 47832447049751) (lf 109962438402120) (lf 6789068429939049660430) (lf 47832447049751)) (node (lf 1564843) (lf 963856087935860764) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 7822320301741961707564) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 1130538755796418572) (lf 3449251) (lf 3449251))) (node (node (lf 125905692598437) (lf 1008906378532118582) (lf 1153052357631524902) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 918820091125661724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008067021611172) (lf 9371900848231422787630) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3408193) (lf 1071941933532561430) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 1062939682415673380) (lf 1138821)) (node (lf 100616656707719) (lf 109962102161480) (lf 9076861034940148318264) (lf 100616656707719)) (node (lf 5436416071) (lf 1144052854287220764) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 1135012671293751348) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907717) (lf 11275468867) (lf 1062958374113345606) (lf 9731907717)) (node (lf 96218744414351) (lf 95667175669790) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 138551887462430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153052362330144976) (lf 1008911876090347584) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 95667109314694) (lf 963877533110681628) (lf 7674737322161552801800) (lf 95667109314694)) (node (lf 93696104730989123407757334) (lf 918839886764146752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167561) (lf 963882481718313036) (lf 5839167561) (lf 5839167561)) (node (lf 2072827) (lf 828747552714588168) (lf 2072827) (lf 2072827))) (node (node (lf 1515657) (lf 918841537910636588) (lf 1153022669609173012) (lf 1515657)) (node (lf 12685058221) (lf 1135001674566696988) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 1135030262943186988) (lf 17248821469) (lf 17248821469)) (node (lf 3293463) (lf 1130534357884059662) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 1130531060959739942) (lf 2483101701)) (node (lf 101716168319113) (lf 1008918473160097859) (lf 140753058463812) (lf 101716168319113)) (node (lf 128107132035271) (lf 900814488306286622) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 138550545334324) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 109962102702152) (lf 1130537660848177232) (lf 13624254603)) (node (lf 20401618988) (lf 109962438246472) (lf 20401618988) (lf 20401618988)) (node (lf 14027399313) (lf 1008923970718318622) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 1135019269705793608) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 107215269134366) (lf 6789140486433576091660) (lf 10134659219)) (node (lf 35737953558581) (lf 1008918476381487180) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 7084333445201925619756) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 1107970729612066824) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8117414155484147122316) (lf 107214061289518) (lf 8707908120375079010326) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 810733700068573212) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 1135007173332877358) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 936833944576983060) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1130517868027969592) (lf 1006706695)) (node (lf 15772016811) (lf 138552692867139) (lf 9076861061328427384936) (lf 15772016811)) (node (lf 1053954476615417994) (lf 138550142418974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 1135012671427969078) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743109) (lf 123158389719136) (lf 1130534364192292972) (lf 95117487743109)) (node (lf 64325255864341) (lf 963864887921655852) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433477) (lf 900815594260594734) (lf 7852433477) (lf 7852433477)) (node (lf 8523800691) (lf 9371900864724097204300) (lf 8523800691) (lf 8523800691))) (node (node (lf 14295474325) (lf 16913031198) (lf 8560181039900245147660) (lf 14295474325)) (node (lf 499739) (lf 1144037460319125600) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 8264961094718503436332) (lf 6510321693) (lf 6510321693)) (node (lf 17248821441) (lf 891797947766325260) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351843) (lf 138550546030644) (lf 9002947946860493013028) (lf 1351843)) (node (lf 614467) (lf 7822284264148849655836) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 918829986730311726) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 1130494776001740822) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 129752774836292) (lf 13355835527)) (node (lf 130304812884109) (lf 92369446895644) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 963870381587218462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 9371954895824997842998) (lf 17114718439) (lf 17114718439))) (node (node (lf 25840603750411) (lf 878300893853155356) (lf 140753864188020) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 864790094165835828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667591) (lf 954863187835650102) (lf 7986667591) (lf 7986667591)) (node (lf 1144050110474928310) (lf 1135030265761759318) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12282159251) (lf 13087604814) (lf 828740401325604878) (lf 12282159251)) (node (lf 1466523) (lf 774711505353801756) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 918828887218683948) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 698140415144149006) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 900825489529700416) (lf 1044936275599589432) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1135019266753003548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 1135030263077404718) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 1130538756467507222) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 1130504672546062372) (lf 155653)) (node (lf 8412526037914533249156) (lf 963875879145463872) (lf 140749836943416) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 138548934721564) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 819754093462863924) (lf 7986798663) (lf 7986798663))) (node (node (lf 1122313) (lf 3473791) (lf 134150821412932) (lf 1122313)) (node (lf 8707709974640019669132) (lf 864776900026302492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 918839882200645662) (lf 52232238784583) (lf 52232238784583)) (node (lf 1144045712696983726) (lf 8265042170506912530496) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961448981879698046982) (lf 864776894858919964) (lf 1152998479547695112) (lf 9961448981879698046982)) (node (lf 31339772698647) (lf 963869285968166964) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 954868685393788992) (lf 65426780905495) (lf 65426780905495)) (node (lf 974953) (lf 130852286586990) (lf 974953) (lf 974953))) (node (node (lf 118209782145171) (lf 139649252352126) (lf 1153049057485979662) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 138549740666908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604047) (lf 9371864818334892130348) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 828747553117241358) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3178833) (lf 1130538757407031332) (lf 1204359)) (node (lf 6715398561535624495238) (lf 963880284506996808) (lf 936857579513495620) (lf 6715398561535624495238)) (node (lf 57729259986953) (lf 105564391079966) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 1135017069340327988) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261111941) (lf 95668451541038) (lf 1130537660177088582) (lf 110512261111941)) (node (lf 131404458745999) (lf 9664315422) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 138552155930654) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753327947984) (lf 1135023667215499328) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 114908697059465) (lf 138551552606236) (lf 9002947931467330224136) (lf 114908697059465)) (node (lf 135802102669463) (lf 138551351181376) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256201) (lf 963886879764824148) (lf 6510256201) (lf 6510256201)) (node (lf 141304224719069) (lf 1130512367248523272) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286299) (lf 1008900880973791267) (lf 9076843000750429503508) (lf 1286299)) (node (lf 16980091037) (lf 7379481341585722294300) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 810743595673223214) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 140747891392526) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 1098969578946330662) (lf 2483200005)) (node (lf 1044936279962468516) (lf 1144026463994478659) (lf 8560226107782356140102) (lf 1044936279962468516)) (node (lf 114362699792520) (lf 1008900880973791262) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906726093) (lf 9371900851529957670964) (lf 15906726093) (lf 15906726093))) (node (node (lf 42333143932939) (lf 112159850332227) (lf 1130533264412213352) (lf 42333143932939)) (node (lf 12148170899) (lf 123156577779808) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 783720904437121068) (lf 7718215763) (lf 7718215763)) (node (lf 139104664461525) (lf 1144024264971239496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190509587) (lf 5235040286) (lf 1153012773467504652) (lf 46731190509587)) (node (lf 101717107974313) (lf 123154966773838) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056415) (lf 1135002775152082988) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 698139315498287116) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1581213) (lf 138550142591022) (lf 7674674287159932289060) (lf 1581213)) (node (lf 17114325167) (lf 9371756723147742019612) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 7896071250339426730030) (lf 1892515) (lf 1892515)) (node (lf 3260711) (lf 1130533258775068692) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 1130534360702631992) (lf 2617368583)) (node (lf 7315234859) (lf 1008923977362178134) (lf 9076870070726705397868) (lf 7315234859)) (node (lf 44535388872717) (lf 918833285130780702) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1135017069474545718) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 139647641436227) (lf 1108015258960576620) (lf 95118293049477)) (node (lf 101716973740197) (lf 819750799357165614) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 1008901985317683246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310421719) (lf 963886874261880910) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136348821) (lf 94569274826796) (lf 1153035863212032012) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 810733698323562524) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 7822284272944942678060) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 1062934733606715404) (lf 3219847) (lf 3219847))) (node (node (lf 10773132750418740527108) (lf 918841538581725238) (lf 9076861023945032040484) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 7527172387765978988572) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 954858784151945262) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 1130512368188047382) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 1130512369127571492) (lf 548871)) (node (lf 10847144912193109418018) (lf 138551351337024) (lf 8707800052675719594040) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 1135023664799580188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1135007173735530548) (lf 16577798375) (lf 16577798375))) (node (node (lf 1188989884648439812) (lf 85771571191836) (lf 17181139012) (lf 1188989884648439812)) (node (lf 3154436111) (lf 954848892573876252) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556295) (lf 1008911876090232862) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248936169) (lf 7822338327135587500096) (lf 17248936169) (lf 17248936169))) (node (node (lf 96216999387275) (lf 918841536836894748) (lf 7674674271766769500168) (lf 96216999387275)) (node (lf 65424633258007) (lf 918834389206007862) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 954873083440300104) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597305) (lf 698139315229851656) (lf 7852597305) (lf 7852597305))) (node (node (lf 12416376981) (lf 810742501865848876) (lf 8560027921910960783380) (lf 12416376981)) (node (lf 4094074925) (lf 6715389547731715719196) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 138550008463404) (lf 17114603743) (lf 17114603743)) (node (lf 3178773) (lf 1130512367651176462) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3277139) (lf 91269867536422) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1144024267454660680) (lf 1044949469739221060) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 117659019165726) (lf 7047028805) (lf 7047028805)) (node (lf 15638012073) (lf 7896125296833490157620) (lf 15638012073) (lf 15638012073))) (node (node (lf 13490266249) (lf 98965710725172) (lf 140754334302278) (lf 13490266249)) (node (lf 1071961176664260750) (lf 16912613406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085556937) (lf 123151745400862) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395719213236274) (lf 9371909865326282195008) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14026940557) (lf 94568939094046) (lf 9076861008551869251592) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 954873081829687368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054145634376) (lf 1008923975550238806) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9445872513900345000124) (lf 1130531058946473992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478020865789331144716) (lf 138551552737324) (lf 6789140491931134230550) (lf 10478020865789331144716)) (node (lf 8523358271) (lf 7895990175650529263644) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 1135006073821233198) (lf 843843) (lf 843843)) (node (lf 3440927) (lf 1130493676355878932) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 140748629696550) (lf 10000343173)) (node (lf 1044936279962452104) (lf 16913031246) (lf 1153049061244076102) (lf 1044936279962452104)) (node (lf 127557309112456) (lf 864786790262095902) (lf 127557309112456) (lf 127557309112456)) (node (lf 130307900154029) (lf 1144052855897833524) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270128132100) (lf 116559172468820) (lf 1099005860682563688) (lf 9887797121270128132100)) (node (lf 16308920467) (lf 810742500590780460) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 918828893258481708) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 1135030264822235208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981059645083369476) (lf 117658683621406) (lf 1153022669072302092) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 1008922874427998292) (lf 12416639145) (lf 12416639145)) (node (lf 1728667) (lf 810742496161595436) (lf 1728667) (lf 1728667)) (node (lf 141304359002305) (lf 738675560435449868) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1843345) (lf 864790095440904244) (lf 936838887815807012) (lf 1843345)) (node (lf 12953575609) (lf 7822239228152575868956) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 7527172397661583638574) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 1130537656821645332) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3391859) (lf 140754334187576) (lf 4765048839)) (node (lf 59926403915789) (lf 138553498820704) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 1008905279020367902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538450182222) (lf 1135019268497834038) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 6346382602072256233604) (lf 107212852936732) (lf 1099009161364930670) (lf 6346382602072256233604)) (node (lf 134702591025317) (lf 95667175931950) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 918833291304992820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323383) (lf 138553498271822) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30238650327059) (lf 100066833752118) (lf 9076861010750892507148) (lf 30238650327059)) (node (lf 1548443) (lf 918820090991067164) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 9371810775139363586092) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 1098963530625744908) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 8707800042780114944038) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 8265042150715703230492) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 7896161322331974303790) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 1130531059885998102) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 1130517866685792292) (lf 548883)) (node (lf 100617059377319) (lf 918844280247222307) (lf 9076843020541638803512) (lf 100617059377319)) (node (lf 4899528773) (lf 9371909845535072895004) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 864790089736650804) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 13087408158) (lf 1130517868967493702) (lf 110510650499207)) (node (lf 61026049810471) (lf 1144000076923781148) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232104501263) (lf 109956397858846) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906709713) (lf 9371864829330008408128) (lf 15906709713) (lf 15906709713))) (node (node (lf 783705509597364358) (lf 954870333855924252) (lf 1044909887320522760) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 1008906381753581622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 1144024267790205000) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 1130493675550572552) (lf 1040507) (lf 1040507))) (node (node (lf 1220745) (lf 900814488306475052) (lf 8560117993903508357140) (lf 1220745)) (node (lf 12953559213) (lf 7822194192156302082076) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 9371900847131911159852) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 1062934733740933134) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3211609) (lf 936839992360697894) (lf 1089541)) (node (lf 101716168335497) (lf 112163272900684) (lf 1062977062656868420) (lf 101716168335497)) (node (lf 5436416009) (lf 810742494416699422) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 954862082686828596) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 105564056191040) (lf 1130533262801600592) (lf 2885804043)) (node (lf 167130062766124) (lf 98967321968692) (lf 167130062766124) (lf 167130062766124)) (node (lf 14027432081) (lf 1008922871206674462) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 918844280381472840) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 100060054863902) (lf 8707502790911056789516) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 112159850348620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 1144037461929738336) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529086) (lf 1130534357481406472) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10537312397) (lf 918829992434565166) (lf 9002839852772854530070) (lf 10537312397)) (node (lf 4228243487) (lf 6715425576528734748700) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 7822239238048180518958) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 137998641954836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 891813891691561016) (lf 11074183301)) (node (lf 11611234443) (lf 1008922871206674499) (lf 1153049061915164752) (lf 11611234443)) (node (lf 15772262603) (lf 954858784151683102) (lf 15772262603) (lf 15772262603)) (node (lf 16980484301) (lf 7822284278442500816950) (lf 16980484301) (lf 16980484301))) (node (node (lf 95118293049483) (lf 117657408553027) (lf 140753058881640) (lf 95118293049483)) (node (lf 31339638579221) (lf 918828891647868972) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1008900885806055468) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 1008918473160114252) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 123151745310750) (lf 1062926485121695756) (lf 117110136283283)) (node (lf 12953526441) (lf 138552827576406) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 9371756731943835041836) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 828747552983023628) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 963869282075697204) (lf 8560226089090658467876) (lf 319523)) (node (lf 1153027620231151800) (lf 7379562406379015110684) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 8265042160611307880494) (lf 7852597349) (lf 7852597349)) (node (lf 3309873) (lf 140754333892628) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 138002668585028) (lf 13355786375)) (node (lf 103915460010125) (lf 139654889193539) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472298815690) (lf 918834384642424862) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13503584176538181550126) (lf 9371900852629469298742) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046286980775231620) (lf 783715955829489692) (lf 140753461534830) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 138550143221806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 138550546071604) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365750) (lf 1135030265627541588) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10256777031044682629126) (lf 109964250382408) (lf 6125057700878335901710) (lf 10256777031044682629126)) (node (lf 1564827) (lf 1008892084880654364) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 7896107278036934131756) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 140747891376140) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 138550679461942) (lf 1153055656166457382) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 7822338307344378200092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 8265105211006091182126) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1130534358420930582) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1130533259848810532) (lf 1204357)) (node (lf 127005875314855) (lf 109964249645128) (lf 9003083065844430651448) (lf 127005875314855)) (node (lf 57729796874311) (lf 94569274638366) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 7527172400960118521908) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 13087604880) (lf 1130533262130511942) (lf 92918464454789)) (node (lf 131403384971407) (lf 98965710602270) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 1144024264971190302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753462198504) (lf 138551350640704) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 79724190736521) (lf 1008895937198424092) (lf 8560181037701221892104) (lf 79724190736521)) (node (lf 101717107957927) (lf 105562780581952) (lf 101717107957927) (lf 101717107957927)) (node (lf 712789) (lf 1008918477992099916) (lf 712789) (lf 712789)) (node (lf 2089211) (lf 1130504670667014152) (lf 2089211) (lf 2089211))) (node (node (lf 101165137297544) (lf 94568939372588) (lf 1044916484390289428) (lf 101165137297544)) (node (lf 12685058205) (lf 9371720694350722990108) (lf 12685058205) (lf 12685058205)) (node (lf 17248821457) (lf 9371954890327439704108) (lf 17248821457) (lf 17248821457)) (node (lf 3375389) (lf 1098963530759962638) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 1062940781927301158) (lf 4630585349)) (node (lf 128105521160357) (lf 1008918479804039244) (lf 1099008059235991620) (lf 128105521160357)) (node (lf 114912455614601) (lf 918828887084204062) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 1144013269854961716) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 109960827043907) (lf 1130538760359821392) (lf 13624270987)) (node (lf 1466419) (lf 112161461502028) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 138552827101214) (lf 15101206673) (lf 15101206673)) (node (lf 7852433461) (lf 9371864833728054919240) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 109955995164702) (lf 9002749775282748817420) (lf 12013707411)) (node (lf 3825655861) (lf 138552156487756) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 7527055302971760164908) (lf 2056413) (lf 2056413)) (node (lf 141304358953199) (lf 1130538755527983112) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960982613777399830) (lf 954858784151855150) (lf 9076861016248450646038) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 7822230220953321111580) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 7379562416274619760686) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 1130517865612050452) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1130531062167699512) (lf 1543577607)) (node (lf 15771984011) (lf 138552693776468) (lf 1153051262549065832) (lf 15771984011)) (node (lf 1679437) (lf 1144009971319816222) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 9371810780636921724982) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787525) (lf 16912769168) (lf 1099008061853302892) (lf 112709673787525)) (node (lf 64324987297813) (lf 1008900884195442732) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704818709) (lf 918829992770109486) (lf 5704818709) (lf 5704818709)) (node (lf 8523800663) (lf 8265105227498765598796) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925125) (lf 139648916504606) (lf 8707754992490189996044) (lf 12147925125)) (node (lf 1007677) (lf 139654889341054) (lf 1007677) (lf 1007677)) (node (lf 6241820749) (lf 1135007173198659628) (lf 6241820749) (lf 6241820749)) (node (lf 1157564759124213952) (lf 1130512367516958732) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1368227) (lf 138550545244212) (lf 9076734923155465437220) (lf 1368227)) (node (lf 680003) (lf 7896071240443822080028) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 7822338317239982850094) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 1130504671606538262) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 138004547862596) (lf 11208417415)) (node (lf 846771849111306380) (lf 774704907478728732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464460) (lf 1008906378532012062) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 7527172407557188288576) (lf 16040911023) (lf 16040911023))) (node (node (lf 43432789794827) (lf 819744752848519196) (lf 140754334679156) (lf 43432789794827)) (node (lf 9002857884217955877012) (lf 900818891184865332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839052823) (lf 963870387090407478) (lf 5839052823) (lf 5839052823)) (node (lf 9372058511608756486326) (lf 9371954913417183887446) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14429642899) (lf 116561320149076) (lf 7305739393590442262542) (lf 14429642899)) (node (lf 2056371) (lf 810740302372831260) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 7822338316140471222316) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 1130485979371716622) (lf 3227913) (lf 3227913))) (node (node (lf 125905692565637) (lf 900827140743299136) (lf 1062950674377506872) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 9371864809538799108124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 9371954891426951331886) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 140754333909014) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 90170355908644) (lf 548869)) (node (lf 8412526040113556504708) (lf 1008911876090232867) (lf 7674737348549831868472) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 1144000075715428380) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 7822239241346715402292) (lf 7986798631) (lf 7986798631))) (node (node (lf 145136138895364) (lf 3506559) (lf 138005084799044) (lf 145136138895364)) (node (lf 1062952877763625100) (lf 900805697045331996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806791) (lf 105558351282206) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960233) (lf 1135017070145634368) (lf 16040960233) (lf 16040960233))) (node (node (lf 9961593105863866925062) (lf 900805692213452828) (lf 6789041405042750504968) (lf 9961593105863866925062)) (node (lf 65424767508519) (lf 1008905282241953844) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 1008911880922333248) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815033) (lf 698134917183275016) (lf 7986815033) (lf 7986815033))) (node (node (lf 963870385950048390) (lf 139651064332414) (lf 9076861011850404134926) (lf 963870385950048390)) (node (lf 4362575925) (lf 1144006674798854172) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 954857684640317484) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 1130504671069667342) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3211601) (lf 140748495478820) (lf 1335431)) (node (lf 8486322024707362447522) (lf 1008916274136809539) (lf 1044943972181000260) (lf 8486322024707362447522)) (node (lf 5436416069) (lf 109962437656606) (lf 5436416069) (lf 5436416069)) (node (lf 15638257833) (lf 9371846808334429126708) (lf 15638257833) (lf 15638257833))) (node (node (lf 11342585993) (lf 95667175841838) (lf 1107994370387132486) (lf 11342585993)) (node (lf 855780147877691534) (lf 116557896908830) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412361) (lf 1144026463994478622) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 9371900858127027437632) (lf 1990771) (lf 1990771))) (node (node (lf 14026940559) (lf 1144003926019784732) (lf 1153035862943596552) (lf 14026940559)) (node (lf 135801968418983) (lf 1144019868133081152) (lf 135801968418983) (lf 135801968418983)) (node (lf 794709) (lf 1008922876038611028) (lf 794709) (lf 794709)) (node (lf 141304224719037) (lf 936833943771676680) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269907) (lf 1008900880973979692) (lf 1153049057888632852) (lf 1269907)) (node (lf 4362592311) (lf 7527055294175667142684) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 7822230230848925761582) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 140754333843470) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 1130537658029604902) (lf 4630683653)) (node (lf 1044928033423917192) (lf 117660831105102) (lf 8707800060372300988486) (lf 1044928033423917192)) (node (lf 1044949476249747592) (lf 138550008184862) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726061) (lf 8265105214304626065460) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957888517) (lf 112163273441356) (lf 1071984265065775208) (lf 24740957888517)) (node (lf 16308936883) (lf 16912810128) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 810742502201393196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 1135023667752370248) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004465157) (lf 13086867486) (lf 828739301813977100) (lf 29139004465157)) (node (lf 12416639157) (lf 16912613454) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 7084360466799689891884) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 1130484879725854732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843357) (lf 138551552753710) (lf 8707691955289546227748) (lf 1843357)) (node (lf 1581121) (lf 7084369465202851627036) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 8265006131814288850990) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 1071941933398343700) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 1130537659237564472) (lf 4764852231)) (node (lf 3020201997) (lf 138552827732054) (lf 9076897092324469669996) (lf 3020201997)) (node (lf 59928820162573) (lf 98961281417246) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 9371846809433940754486) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479093893) (lf 139651064135806) (lf 1130538762238869612) (lf 112710479093893)) (node (lf 99517816152213) (lf 864786795630952494) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206549) (lf 138550143418414) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204310421687) (lf 1008922871206674510) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136283269) (lf 107213927809068) (lf 8781695091172493295628) (lf 117110136283269)) (node (lf 1564861) (lf 819740897712521244) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 7896071249239915102252) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 1130533258238197772) (lf 3227907) (lf 3227907))) (node (node (lf 10773348927599370608674) (lf 954863187500105782) (lf 1153055656032239652) (lf 10773348927599370608674)) (node (lf 42336097181701) (lf 900805692616146972) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906709733) (lf 963865983540903982) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 936833944711200790) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 936838887815544859) (lf 155659)) (node (lf 10847144907794593103878) (lf 138551350550592) (lf 9002947957855609290808) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 9371900838335818137628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 9371765743541136310324) (lf 15638257863) (lf 15638257863))) (node (node (lf 145140366778374) (lf 107212853870620) (lf 17180876868) (lf 145140366778374)) (node (lf 7449468967) (lf 963856091828633628) (lf 7449468967) (lf 7449468967)) (node (lf 43435743043599) (lf 138551350525982) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040927441) (lf 7896125303430559924288) (lf 16040927441) (lf 16040927441))) (node (node (lf 96216999387271) (lf 85767142006812) (lf 9002839845076273135624) (lf 96216999387271)) (node (lf 34638307581975) (lf 100065222443062) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951430) (lf 963880282695057480) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 958521) (lf 1130484879457419272) (lf 958521) (lf 958521))) (node (node (lf 1237129) (lf 878300894926897196) (lf 6789149498030877360148) (lf 1237129)) (node (lf 4094074909) (lf 7379472334386467536924) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 7896161321232462676012) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 936833944174329870) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3342675) (lf 137999849914406) (lf 1597579)) (node (lf 101716168335525) (lf 1144024264971190339) (lf 1062963868517138500) (lf 101716168335525)) (node (lf 4899512329) (lf 123156577386526) (lf 4899512329) (lf 4899512329)) (node (lf 1049465172316979368) (lf 8265060178308352278580) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454313395251101828) (lf 100066498052150) (lf 1044949473161969744) (lf 7379454313395251101828)) (node (lf 1071961176664227982) (lf 139647641436190) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432137) (lf 16912072734) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 1135030264285364288) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026940553) (lf 107213926793246) (lf 1153055654153191432) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 1008916277358231624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 138552827773014) (lf 778333) (lf 778333)) (node (lf 9445872513899808129212) (lf 1062934733338279944) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164998020038606868) (lf 810743593928343587) (lf 7674584207470803320854) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 8264925057125391384604) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 9371756733043346669614) (lf 843811) (lf 843811)) (node (lf 3473695) (lf 747682760227078164) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 140754334040102) (lf 11074084997)) (node (lf 1400875) (lf 139646433083459) (lf 9076861042636729712710) (lf 1400875)) (node (lf 1663051) (lf 900815587817930782) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 7379562420672666271798) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 116557896908867) (lf 1130537662458789992) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 819749699845537836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 94569274916908) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 9371954905720602493000) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312403) (lf 117653516083230) (lf 891789696731480076) (lf 10537312403)) (node (lf 106115288703145) (lf 138552693358676) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 7822230229749414133804) (lf 2056395) (lf 2056395)) (node (lf 17249067233) (lf 1130493675819008012) (lf 17249067233) (lf 17249067233))) (node (node (lf 1843393) (lf 864790088998453300) (lf 1044925280483311652) (lf 1843393)) (node (lf 12953559225) (lf 7896026204447548293148) (lf 12953559225) (lf 12953559225)) (node (lf 8929278100447367282850) (lf 900815588220796974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 1107970730417373204) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3424627) (lf 108862053597252) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 138553498271811) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 138550545121310) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538450182190) (lf 1008906378532208694) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7526974222789667537028) (lf 92369916755996) (lf 1130537662861443182) (lf 7526974222789667537028)) (node (lf 134702591025301) (lf 954858788178526254) (lf 134702591025301) (lf 134702591025301)) (node (lf 134154714497172) (lf 98967321428020) (lf 134154714497172) (lf 134154714497172)) (node (lf 140204310192311) (lf 1144037459110920270) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832446984211) (lf 107214598897718) (lf 1153051256375050252) (lf 47832446984211)) (node (lf 2056381) (lf 85767141703708) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 7527172396562072010796) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 1130537656284774412) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 1008906378532012067) (lf 1153035864956862502) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 1135017067729715228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 8265096203806836424750) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 1062934734277804054) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 1044925283906158628) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 918844286085726280) (lf 1153049060304551992) (lf 96218610196615)) (node (lf 57729259987013) (lf 1135030261869445148) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 7822284277342989189172) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520455) (lf 11275468835) (lf 1044943975603830854) (lf 11342520455)) (node (lf 61026049777679) (lf 11275468830) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 954873077803057182) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248919761) (lf 954868679756595264) (lf 17248919761) (lf 17248919761))) (node (node (lf 95667176464522) (lf 963859940924637212) (lf 1098953083654275080) (lf 95667176464522)) (node (lf 93696104730989123407855638) (lf 138550680092726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 112161460961356) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007731) (lf 747682759421771784) (lf 1007731) (lf 1007731))) (node (node (lf 1515669) (lf 900827139401121836) (lf 8707691946493453205524) (lf 1515669)) (node (lf 12953559197) (lf 7895981168451274506268) (lf 12953559197) (lf 12953559197)) (node (lf 17248821471) (lf 8265105209906579554348) (lf 17248821471) (lf 17248821471)) (node (lf 3211543) (lf 1130533258372415502) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3359067) (lf 1130517866820010022) (lf 872488965)) (node (lf 128105521160359) (lf 963882483530252364) (lf 1099005860212703300) (lf 128105521160359)) (node (lf 57729796874249) (lf 819749693805658142) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 963869282075787316) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 105562780491840) (lf 1071971070926241872) (lf 9597722763)) (node (lf 20401471532) (lf 100066833596470) (lf 20401471532) (lf 20401471532)) (node (lf 15101206729) (lf 138552692867102) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 7822338331533634011208) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 105564055535646) (lf 7305577262904345001996) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 954875280852942924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 6641611587432091074604) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902398014) (lf 1098963530357309448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 103914386137229) (lf 918841538044854318) (lf 1044917583901917206) (lf 103914386137229)) (node (lf 8523341871) (lf 7379508363183486566428) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 7896026214343152943150) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 891797948303196180) (lf 3195173) (lf 3195173)))) (node (node (node (lf 738671712145571973) (lf 3211625) (lf 1130512370469748792) (lf 738671712145571973)) (node (lf 15772000427) (lf 1008922877850550356) (lf 8781713142954398154832) (lf 15772000427)) (node (lf 13758980235) (lf 963865983540641822) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 7896071254737473241142) (lf 16980484269) (lf 16980484269))) (node (node (lf 112710479093899) (lf 123156242235488) (lf 140754334580840) (lf 112710479093899)) (node (lf 31339638464533) (lf 94567664304172) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 138550009200684) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041811574325428) (lf 8265096220299510841420) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10537312389) (lf 16912769054) (lf 1071933684510654476) (lf 10537312389)) (node (lf 864792845495992488) (lf 1144031962760986710) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 819749695416352812) (lf 6510321749) (lf 6510321749)) (node (lf 17249050817) (lf 85221546950668) (lf 17249050817) (lf 17249050817))) (node (node (lf 352291) (lf 1008905283517022260) (lf 8707800041680603316260) (lf 352291)) (node (lf 565315) (lf 7527136358968959959068) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1135017068937674798) (lf 7047258181) (lf 7047258181)) (node (lf 3195187) (lf 738675561106538518) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 127553751547972) (lf 10134610055)) (node (lf 130304812884133) (lf 139654889758846) (lf 130304812884133) (lf 130304812884133)) (node (lf 990906280989769868) (lf 100060793061406) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718443) (lf 8265105215404137693238) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046286980976582788) (lf 878297595318222876) (lf 140754334629998) (lf 7527046286980976582788)) (node (lf 9002857885867424759972) (lf 1144009972528431150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667603) (lf 900819992307105846) (lf 7986667603) (lf 7986667603)) (node (lf 1144050111280234678) (lf 9371954912317672259668) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10256777044238822162438) (lf 112161461657676) (lf 7674584203072756809742) (lf 10256777044238822162438)) (node (lf 2056383) (lf 138548934328348) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1135017068803457068) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 140754333827084) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 138551552819254) (lf 891813885987291192) (lf 125906229469349)) (node (lf 1630279) (lf 7896125283639350624284) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1135024765519183918) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 1130537656955863062) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1071946881670430756) (lf 1335429)) (node (lf 127004935774343) (lf 954873085252239432) (lf 9076897063737167347768) (lf 127004935774343)) (node (lf 44535120453641) (lf 95668786282526) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 900818886755680308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110510650499205) (lf 94568939913260) (lf 1071965573368102982) (lf 110510650499205)) (node (lf 105015105872015) (lf 105562780467230) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644899552838074382) (lf 954875276826345502) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130857723298000) (lf 1144019866924728384) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9731956877) (lf 1008892084880957468) (lf 1153030365385375752) (lf 9731956877)) (node (lf 105015777091751) (lf 954868683783176256) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510272585) (lf 138552156684364) (lf 6510272585) (lf 6510272585)) (node (lf 2056435) (lf 85221278515208) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 107213927071788) (lf 8560226080294565445652) (lf 1269787)) (node (lf 16980091061) (lf 6641611578635998052380) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 7084360467899201519662) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391773) (lf 1130537656418992142) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1130533259983028262) (lf 1409392645)) (node (lf 128104447385737) (lf 138552155930659) (lf 1108015258624950340) (lf 128104447385737)) (node (lf 128106595147913) (lf 94563234840606) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 7896161325630509187124) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 109964250185800) (lf 140751448268880) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 11275468878) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 138553498271774) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664576213) (lf 954873077803106376) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 109964249595934) (lf 1153011673955860492) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 1144026465202847820) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 783720898397323308) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106334) (lf 140747891343368) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777399822) (lf 963877534318641198) (lf 1153055655092715542) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 7896017197248293535772) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 7527136368864564609070) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 1044920335634071572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 1062950677531951160) (lf 2617319431)) (node (lf 1417261) (lf 1144030862041055299) (lf 9076897090125446414440) (lf 1417261)) (node (lf 59928551710789) (lf 819754091852234782) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 900819986267308086) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293082253) (lf 16912613443) (lf 1130537662727225452) (lf 95118293082253)) (node (lf 93089501971846011145191444) (lf 138550009004076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852433429) (lf 95668786544686) (lf 7852433429) (lf 7852433429)) (node (lf 8523800631) (lf 1135024767532449868) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408773) (lf 139646432993310) (lf 1153030365653811212) (lf 14295408773)) (node (lf 516147) (lf 92369445961756) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 7379562415175108132908) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 936833944040112140) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 1144013269854871604) (lf 1153035864822644772) (lf 1400995)) (node (lf 1630403) (lf 8265006121918684200988) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 7896125293534955274286) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 85222218039318) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 130852286480452) (lf 13355901063)) (node (lf 1062952877763674276) (lf 783712106733486108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472298815628) (lf 138550679355422) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17114718383) (lf 900825483825446976) (lf 17114718383) (lf 17114718383))) (node (node (lf 25840603750407) (lf 819740898585133084) (lf 140753998405750) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 918833289694380084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986667543) (lf 1008906383364194358) (lf 7986667543) (lf 7986667543)) (node (lf 7986913385) (lf 1144052858850623584) (lf 7986913385) (lf 7986913385))) (node (node (lf 12282159239) (lf 123156577386563) (lf 1153022669206519822) (lf 12282159239)) (node (lf 1400987) (lf 900812294920405020) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 7896125292435443646508) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 738675560569667598) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 105558351306816) (lf 1071957873766465592) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 954848888547295260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 1144052855495180334) (lf 7986864231) (lf 7986864231)) (node (lf 3195205) (lf 747687708499165220) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 137999715696676) (lf 90119)) (node (lf 1368103) (lf 1008911880586788928) (lf 1153030368606601272) (lf 1368103)) (node (lf 963880284776317062) (lf 7896161312436369653788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 7896026217641687826484) (lf 6912794663) (lf 6912794663))) (node (node (lf 1188989884648439812) (lf 3539327) (lf 135250333057092) (lf 1188989884648439812)) (node (lf 1433647) (lf 918820095554846748) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 954868679756480542) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936173) (lf 9371846814931498893376) (lf 17248936173) (lf 17248936173))) (node (node (lf 9961593105864873598986) (lf 900827138327379996) (lf 7674584199774221926408) (lf 9961593105864873598986)) (node (lf 65424767508503) (lf 138550545874996) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 918844286421270600) (lf 135804653068487) (lf 135804653068487)) (node (lf 974905) (lf 1130480481410842632) (lf 974905) (lf 974905))) (node (node (lf 1237141) (lf 783720904101576748) (lf 1153052356020912142) (lf 1237141)) (node (lf 4362575917) (lf 6420241642551826022428) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 963864884029276204) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 85221681168398) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3244369) (lf 140754334023716) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1008916280780783688) (lf 1098987168514752580) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 112161460944926) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 918833285265195060) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490069641) (lf 107214061830190) (lf 1130538759688732742) (lf 13490069641)) (node (lf 1071961176664260774) (lf 117657408552990) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 116553870327838) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 8265105220901695832128) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940489) (lf 1144000075715338268) (lf 1153049057083326472) (lf 9731940489)) (node (lf 135802505322663) (lf 918844284810657864) (lf 135802505322663) (lf 135802505322663)) (node (lf 696393) (lf 138552693555284) (lf 696393) (lf 696393)) (node (lf 9445872513900345131228) (lf 1130517864806744072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269899) (lf 1008913530458210348) (lf 9076861015148939018260) (lf 1269899)) (node (lf 4362592303) (lf 783712102304301084) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 7896017207143898185774) (lf 827427) (lf 827427)) (node (lf 3359007) (lf 698140415546802196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 1107976778201088038) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 123151745400899) (lf 9002947965552190685254) (lf 8560118005452542083208)) (node (lf 127556839325832) (lf 1144008871808172062) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639757) (lf 1135030263480057908) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143932933) (lf 9664315459) (lf 1130534363923857512) (lf 42333143932933)) (node (lf 12282388627) (lf 139649252196478) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 819749701456150572) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 9371900862525073948744) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 116559171977246) (lf 7674674273965792755724) (lf 46732801187861)) (node (lf 106115288719529) (lf 139647641436238) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 7379508371979579588652) (lf 1728715) (lf 1728715)) (node (lf 17249067261) (lf 698140415009931276) (lf 17249067261) (lf 17249067261))) (node (node (lf 12953297041) (lf 819754099167117364) (lf 9002839860469435924516) (lf 12953297041)) (node (lf 4362592313) (lf 7527091322972686172188) (lf 4362592313) (lf 4362592313)) (node (lf 1925315) (lf 1135012670891098158) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1130534358286712852) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3342703) (lf 1130538758749208632) (lf 2617434119)) (node (lf 7315234853) (lf 138552827101251) (lf 1153056760375722092) (lf 7315234853)) (node (lf 59928551661581) (lf 954862082686615582) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 7822338321638029361206) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 89620666892316) (lf 140753327317100) (lf 112711552835717)) (node (lf 134702322573477) (lf 900815592649981998) (lf 134702322573477) (lf 134702322573477)) (node (lf 134155184283858) (lf 819754099502661684) (lf 134155184283858) (lf 134155184283858)) (node (lf 135805995245751) (lf 138552692867150) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7822230220957683957892) (lf 95668787241006) (lf 1153049057351761932) (lf 7822230220957683957892)) (node (lf 1548467) (lf 864776894657314844) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 8265006130714777223212) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 1071941932861472780) (lf 3260675) (lf 3260675))) (node (node (lf 10773348923200854310916) (lf 954870335600754742) (lf 828753595465138214) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 7822320292945868685340) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 1008901980485697582) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 1130517865746268182) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 936838892849070116) (lf 286731)) (node (lf 10847144912192639614982) (lf 1144019869408149568) (lf 1153035866164822072) (lf 10847144912192639614982)) (node (lf 1646665) (lf 8265105201110486532124) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 7379562419573154644020) (lf 15638257831) (lf 15638257831))) (node (node (lf 145140366778372) (lf 10939924510) (lf 17181925444) (lf 145140366778372)) (node (lf 7449600047) (lf 1008892088102420508) (lf 7449600047) (lf 7449600047)) (node (lf 61028197556239) (lf 1144019866924613662) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248936145) (lf 8265060184905422045248) (lf 17248936145) (lf 17248936145))) (node (node (lf 783705509597364358) (lf 954852741669879836) (lf 891787497708224520) (lf 783705509597364358)) (node (lf 65424633159703) (lf 954863186225037366) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1008916278968844360) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 860217) (lf 698140414741495816) (lf 860217) (lf 860217))) (node (node (lf 1515671) (lf 864785690750451747) (lf 828743699860488212) (lf 1515671)) (node (lf 4094009373) (lf 7527046286976412385308) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 8265096202707324796972) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 1044920335231418382) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3539285) (lf 891803996086911014) (lf 1335443)) (node (lf 92919941079177) (lf 1144024269602144328) (lf 1098992666072973380) (lf 92919941079177)) (node (lf 57729259970569) (lf 16912810014) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1135019268363616308) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 100065222352950) (lf 1130531063778312272) (lf 1138699)) (node (lf 8781505959233624260750) (lf 94569275457580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724066449) (lf 139646433083422) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662547) (lf 9371954901322555981888) (lf 16443662547) (lf 16443662547))) (node (node (lf 936828446616682632) (lf 95662008287262) (lf 5534662810227242549260) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 138551888052296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 1144031964371599446) (lf 778267) (lf 778267)) (node (lf 9335178535360133824700) (lf 1130533257969762312) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020038606860) (lf 900815593925050414) (lf 8560027923010472411158) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 1135002774078341148) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 7379517380278345973806) (lf 942147) (lf 942147)) (node (lf 3490079) (lf 1130504671472320532) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 101165472186424) (lf 10000375941)) (node (lf 3154485291) (lf 963886874261880899) (lf 1153055658313941062) (lf 3154485291)) (node (lf 5302231115) (lf 918829986595848222) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 7527136373262611120182) (lf 15906676941) (lf 15906676941))) (node (node (lf 95117487743115) (lf 116561319952468) (lf 1108013062084804712) (lf 95117487743115)) (node (lf 1482805) (lf 864785696119324716) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 954857690277511212) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513849524) (lf 1144052857240010824) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12147925139) (lf 117660831105054) (lf 936825693676273676) (lf 12147925139)) (node (lf 12953526453) (lf 1144030863249358932) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 8264952087519248678956) (lf 1663131) (lf 1663131)) (node (lf 17249067201) (lf 747682759690207244) (lf 17249067201) (lf 17249067201))) (node (node (lf 123158188490896) (lf 900827139937992756) (lf 7674737337554715590692) (lf 123158188490896)) (node (lf 17248559293) (lf 8264961085922410414108) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 7822320302841473335342) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 1130538756333289492) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 138001997414468) (lf 10134560903)) (node (lf 95119232770189) (lf 1144037459110920259) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 1144013269854748702) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 8265096208204882935862) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046280383705464964) (lf 107213659275292) (lf 1108016360619688046) (lf 7527046280383705464964)) (node (lf 134702859460757) (lf 963865987433283630) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364884) (lf 954862088324022324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805189939383) (lf 8265105231896812109908) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650327047) (lf 105564391891008) (lf 1153055654421626892) (lf 30238650327047)) (node (lf 1564851) (lf 954848888546902044) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 900814488709169196) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 1107970729880502284) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 1008906383028650038) (lf 9076861025044543668262) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 9371846795140289593372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1135023666007539758) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 1130533258909286422) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1130531060825522212) (lf 1106053)) (node (lf 127005338443943) (lf 918844288233209928) (lf 9003074058645175894072) (lf 127005338443943)) (node (lf 40136939708425) (lf 9371954881531346681884) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 8265006135112823734324) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004103) (lf 11275624592) (lf 1130531063107223622) (lf 13490004103)) (node (lf 91277957943849737030778894) (lf 94567664025630) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 1008916274136809502) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886993) (lf 963875879145553984) (lf 17248886993) (lf 17248886993))) (node (node (lf 95667176464518) (lf 963856087936163868) (lf 140746615717896) (lf 95667176464518)) (node (lf 93696104703966975552176150) (lf 900825488254632000) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 954875282463555660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007723) (lf 1130494775062216712) (lf 1007723) (lf 1007723))) (node (node (lf 12416360585) (lf 918828892922937388) (lf 9002839851673342902292) (lf 12416360585)) (node (lf 16980123837) (lf 8264916049926136627228) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 1135024765384966188) (lf 15101305041) (lf 15101305041)) (node (lf 3277079) (lf 1071941932995690510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1044926383417786406) (lf 1409359877)) (node (lf 128104447402121) (lf 1008918477656555596) (lf 1108013059601662020) (lf 128104447402121)) (node (lf 7047028745) (lf 864785690750451742) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 1008905279020580916) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 107215269789760) (lf 1130534362313244752) (lf 11476770955)) (node (lf 20401618990) (lf 105564391735360) (lf 20401618990) (lf 20401618990)) (node (lf 123709085524113) (lf 1144030862041055262) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 7896125307828606435400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570224147) (lf 105557613084702) (lf 6789077436038792790028) (lf 5570224147)) (node (lf 1515577) (lf 963882480107700300) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 6715398563727063498796) (lf 1810643) (lf 1810643)) (node (lf 14093884496544365527102) (lf 1130537656016338952) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 121506572181645) (lf 95668451000366) (lf 8560181045397803286550) (lf 121506572181645)) (node (lf 8523341855) (lf 7527082315773431414812) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 8264961095818015064110) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 1130512368053829652) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3228009) (lf 936849887965347896) (lf 1105927)) (node (lf 11745452171) (lf 138552693514324) (lf 9076861048134287851600) (lf 11745452171)) (node (lf 15772246155) (lf 1008901980485435422) (lf 15772246155) (lf 15772246155)) (node (lf 15906480301) (lf 8265006136212335362102) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 123154966773827) (lf 1071986464089030764) (lf 112711552835723)) (node (lf 64325255864357) (lf 954857688666898476) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241820741) (lf 819750800967778350) (lf 6241820741) (lf 6241820741)) (node (lf 2023543) (lf 1135023668020805708) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 16911982622) (lf 140746884153356) (lf 12147990677)) (node (lf 499763) (lf 138553498665056) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 7822239236948668891180) (lf 6510321741) (lf 6510321741)) (node (lf 141304224555201) (lf 137998105083916) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 417827) (lf 1008905279020490804) (lf 8781587017975575740452) (lf 417827)) (node (lf 581699) (lf 864776895597117468) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 9371846805035894243374) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 747682760361295894) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 138004279394372) (lf 11208351879)) (node (lf 130303739076749) (lf 85771570888732) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 954863182198259742) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943791) (lf 1135030263614275638) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1130538762775740532) (lf 1171471)) (node (lf 9002857885867424759956) (lf 819754097892048948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151127) (lf 100066833055798) (lf 5839151127) (lf 5839151127)) (node (lf 1112522164304265398) (lf 1144052858045317204) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256777044239291965446) (lf 112163273637964) (lf 1153012773601722382) (lf 10256777044239291965446)) (node (lf 1466539) (lf 1144000075715035164) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 9371846803936382615596) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 698139315632504846) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 1144021519950659638) (lf 936849882932084792) (lf 99517413499013)) (node (lf 47834058006599) (lf 8265060165114212745244) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 9371909855430677545006) (lf 7986815079) (lf 7986815079)) (node (lf 3522881) (lf 1107970730551590934) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1130534359360454692) (lf 1597573)) (node (lf 100617059360903) (lf 963880282359513160) (lf 1153055657374416952) (lf 100617059360903)) (node (lf 7047028807) (lf 98967321215006) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 7822320306140008218676) (lf 1908841) (lf 1908841))) (node (node (lf 11342520453) (lf 94567664214060) (lf 1130534361642156102) (lf 11342520453)) (node (lf 131404458746023) (lf 109960827043870) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 963882476215304222) (lf 1712209) (lf 1712209)) (node (lf 140753462198480) (lf 7896161332227578953792) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 114908697059469) (lf 138549405122588) (lf 8560226073697495678984) (lf 114908697059469)) (node (lf 101717107859607) (lf 963875883037933632) (lf 101717107859607) (lf 101717107859607)) (node (lf 794711) (lf 117659019165774) (lf 794711) (lf 794711)) (node (lf 2056427) (lf 137997836648456) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 954857684640227372) (lf 8707908119275567382548) (lf 237595)) (node (lf 12684992669) (lf 6715398554930970476572) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 7379508373079091216430) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 1107970730014720014) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 1071947981182058534) (lf 2483134469)) (node (lf 128105521160329) (lf 138552156643404) (lf 140753326932036) (lf 128105521160329)) (node (lf 128107132035209) (lf 954857684640038942) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 8265096207105371308084) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 112159850332195) (lf 140754334384208) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 116559508013140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 1144037459110920222) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 963880277192065096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 112155286855710) (lf 7305658327697637818380) (lf 1220629)) (node (lf 4362543157) (lf 116557896908878) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 7822203208151649861676) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106302) (lf 140754333794312) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86441664369572064459407374) (lf 1008901980485607470) (lf 7674593222366639472676) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 8264952078723155656732) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 864786791201767470) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 1130531059751780372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 1130533261190987832) (lf 4764803079)) (node (lf 3020251173) (lf 1008923975214694486) (lf 1153055660595642472) (lf 3020251173)) (node (lf 42336231399437) (lf 864790088797028382) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 7896107283534492270646) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479126669) (lf 16913031312) (lf 1108015258624950299) (lf 112710479126669)) (node (lf 93091568025198314593337380) (lf 1144008873016803372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045589) (lf 954858789789138990) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 1135030265090670668) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295670933) (lf 139651063988254) (lf 8560226075896518934540) (lf 14295670933)) (node (lf 1007679) (lf 774704900767727644) (lf 1007679) (lf 1007679)) (node (lf 6241755165) (lf 7527136367765052981292) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 1044920335097200652) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 864791194952532022) (lf 8707908128071660404772) (lf 1466531)) (node (lf 1663171) (lf 1135012669683138588) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8265060175009817395246) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 137998776172566) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 130850138996804) (lf 13356032135)) (node (lf 1062944631225090188) (lf 810733704497758236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523139655) (lf 1144014369366392862) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773485231) (lf 7822320312737077985344) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 43432789794823) (lf 878301993364799516) (lf 140754334695542) (lf 43432789794823)) (node (lf 1499191) (lf 98965710815284) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 138550680289334) (lf 47834326425623) (lf 47834326425623)) (node (lf 974965) (lf 90170356359204) (lf 974965) (lf 974965))) (node (node (lf 14429642887) (lf 16912810147) (lf 1044913185855406094) (lf 14429642887)) (node (lf 2056363) (lf 918826693429919772) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 8265060173910305767468) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 747682759824424974) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855906) (lf 954868685058244672) (lf 1098979471933341752) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 963856087936253980) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 7379517383576880857140) (lf 7449927751) (lf 7449927751)) (node (lf 3227973) (lf 1130494776941264932) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p39152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d442787fd10ce1e4c00185ab002205d49df803b239500463569013201e04cc8c4845d2592141428385510c720e0c17787250d99000e31791db23b21ab42f391dd0c1a404c80792c909e61414283817702ea00440018133026e04d48c4845d0aa218dc8eb8013202216c4355886b10da21e4439887f10720fbc337866b051e161c39a445d89ca1c8c36543efa02240342c291cb07e20fbc26b845d0a654efe28d83f123954d369a691d2a77b074c303820ea777183c97953af83a60c0c10793af0f794d368e7805f2766470c9dd91bf03b6183c11a822906424d329ddd1cf0c0e074c02f808d0efa21043e2820d051a4ee68eb868b23b94ed6145820ca767017c1eb87070e1a02348ee91db23b21dfc3be860b0d5a1fb4420880f0f8a4ecc8df93b5065246b427d83fd0bfe4ede34591d6a76b0f5c37b935f09e6475c2ff83fca7670f5c0e98607041e0ff417f84f30ded4ec61438118a69b476c9a693aaa75f21d43bb808ca75b20349d4820ca7570f5c30184f907f94ea642087c4a74f150423953a58b8a1a0a9d1d31710a54e86146820ca73f1714365539d87aa177c26c83f08a2b18ac22445138a2614fc28a539b80fe4b5a9ccc4c70a214e5e0c99188a72b136c1f85393861e4dfa9c8c6030a060ff29c7c85901164e36420877c8667185c039840a86630cc41b78332a717012408d9368a713179c316538780c202c400a530d83a24c329bfc1d326fd4e163e0878990de1e229c1c1d3041a4e0699c808aa6ff17ec033820e880b0f74202537d83a604cc181820f26f705d43e1879790ca1e5a17ec07908110be617e836705f14ae603f92b8a6f305642b584ea9c3338641c283871aa14dde29d853507821d0236ac1d900a207f2367c6d50b6e1b3a9bac0b501d54dce35686cca6e30efc195536f8b9600c2928d36f24a24dbc90452518e1a4942135c7ed10b5079e0e8803f04d6079a9b7c70f0e1248329b6c6ad26bd4dae05a810ea6d302d407753678e361c643ad46f98d5a1b4237ac6f50b7e1be29b2c1db04571864115536387764b329b0c8870fd70d8c3fc87ea8fc721cc3f1535f8c221cec379535d8de61bc4194850ea6b70c8c2875359816a03b29abc1a7034603b29aac4c90d6d4d4e05a8110a6a307741298030a69f0fec9a6d32901194d2e02f932ca6930c141075347804a17329a2c60707f70f5c1fd53438e121c3c90e534187ae01ac1fe533f85820e0a99ec36b06fa09ea99dc1db0c2a173299cc1170eed4c7620e931ca66f0a2c5755335960e1aec5a6533381121ed63da933190ee1de242bc8570fa321bc3e8532f8c420834993c11710a51f3643a87cca63b4c749938088a65b0f5c1fd932b81124ca6403932790ea1dda976c02325d94c9621a841b1e454c8e12882a4a643419416a8fcaa63f173438e86b30aa14c761eb81d30f7a201c10786df07f94c6e00a87b310ea1d720f5c1d1256a07aa438c38907911dc63b88870a6330f541f7531790ea201a98ac53d0a9e11d267ac30519e94c4e0e881e6a61f1c74987531187aa175421383eea61f1abc2a8530d85aa175c02181e881eb1b1c39540f181e2006407a530b8ace11d2984c71b0b1a1bb43a0530783420ecc08081bca60b1b0c35e85cc8ea3211c42487f48e5b1c6c1de858b0ea21d0430883970aca1cb431992fca607162c38d875126030ef43a152ff8ada1cb297ec7190e561cb435685eb0b994bee0ec804d0bde0bac11c82028ec700543b18760a5f3164439b92f7a4ee210a97ac3c30e894bce0ed831f046a08a2978c5d703cd1e461e0873e8ed71dac3c852ef8b1e073a976c02902214bae1648382a5d30b0419647458e361d123c6c8770f19218e43a88629f333e647cb85509007210440152e790ee1ed2972c6ad0ded4b8e21c87bb8c1a4b8209dc13b07051dbe3b787ba817b069c05e40bb81760442203c3dd080d4b861ee8408a5bf184c96ec61b054d4b5e1ee92d6a5a30da415547a7a5a21e9a96dc66305554b6624c92838ee61eb240fd283103d4b5e30d8408a5ab186411452d383b608aa968c87d10854b3e0a8815d00614b3612882aaa597159c27452c987ba1032963c3dd258b186c20652c383b6186c11552c18ffe1e0e4378782903721f440d478f90ca1e3a42fc86f10bd1f7635686ca8eeb1dd43ee52bf8aca0e7495ec7190e594aee43b87fca573186c11452b78f3a21123b9c773103d1f2643c87c8a56b200c42087b8a5670e4c94f47db8ffa21dc419479f8fb621cc3cf473f8e361cfa958c7fd10ee2152957c1a702214ab61d583b51b7521ee43d887d0fad4aae12882a6a553094432e81f104f94a9e2d986f2a54b0edc63852a3866a0ddc15752a183ba077c1c1529f84a20a0294ec33f1c494a6e22a8550a5331c641d0865f0e5d4a5e03680ad0032044294ac07502214a4e1d29284a5231fc43cec8790f394a3e0f6839904f51f6643c87d8a51b0f7c1f08550a51722f445c8030a5130b04943c25107320e0a942c2bd062921363d9811790ea1ef208ac1150042045a3fbc7750fed1d7e3af884d0b614a0e43488828f9721a43e54139827200c2940c4c709d549fe0368110a4fb1fbc93dc87d0f4d49e644287af90921eba93bc87d10f549d61cc827ca4e721ec43e87eea4e3067c2ac8389035949be0d0857b075206ea936c45308e549ae31d837d0aa1) (ReplayFast.packedGroup 6 0x1ec80652c38c2e4f5a95cc07b27754a661e09308a51301fc96151dd8ada4a628b9c06500d645ca8edc37706e20cb241ecab50dba2b1a142c4c70a1909fe13f836905091fa629983630fd220f23f2c42b0fc9476630b92e0a3af01cc97051cf808a1f928e1c073237f184c97051ad877e4a223d1c7a306c61fa642487e88f8f1fb43e344d78c22135a8c4c1d3051a4cba8bad3270c41441e8e18199000540360ed832925a934369d1862090cf112c970485b83b60c8430c82248cdf076c33747e587aa17549ca47bd8076022a3bec3d727890fc61ea83f0841f074c107466d83a617ec9db45a183a616b414a93ac89af1cec378422b80f6076c194822a881317ac26b4003a20e000c20484f30f7a473c8e185a10cda46b428592c48cdb000c27987bd239e4ae48df93e9086e403400185fb03a61df442087c526fe08349c982ff051a476c8eb870923b24db48ee45a1a386441c20480030c3e09140018437011a000c96284f30f7a473c03f8003086e1dfc3f687e525860a1c433885b0c36000c38491d923ba1ab49af86f323ae1cc42fa866d0b4218823f2d2e500051ef6001843707ae17e402f87e507f910268838d0d23864624204440d83b64f9a204d3e9000610dc95c91bf081a10243de440d800617ec1ee917527d6103295cc00303b64ae4972c321258b1c0c8ed51899a1a0f74001861f048a01fc9624d0d8006441c21b861f239e11242fc805f23864f7c8df824503a6343427d84f9235a476c19193ed231200dc045877f0efa1fb4420885b0f8a083414691d70c224b929efc05f000617e421b93ed231200dc04587e50efe4eac3f691db10b64f7a9f6c05f000617e41eb843703161f949e291aca387000c38791c2a7d7186c30991bf23ae4e860e993a0a2eb000c03f8079237e4f948ba53e980ba4fa40ed91bea7d3017402d91bf235a4f9e18f92b8a7cb17ec40353e380f24b229f0c5d50bea1882337c6190cdd4f7e30c832125cb4b9431085d323b1474e03f92c684d71dfc1358620a01f09ac3bf47e58006108c435440990ea1ddc0464003a3a61f9430683dd0006103c8078409220d472e99c8084a01f000c21691ca8a0f141c80753dd810a09a49edc77d056a21043e953d98c1a4f461ee93d0a7af0f7403e850b08154df6033937ca7ab159c27553d3801a0412204c07308114f462078408a79f090431652f98af24be242ec87710b91e1643a8784a79b09a42ed846726994f2e3e682b4a77304649dac28705694ece0148118a6f70c3c281937b27791f968e780030826472a0b9c87d0fca0d8a001d1d3000605cc03c917500e6441c03f91bf00ae02343be88410f8a201c30093b88ec3074c145808d267208220b9c00323a61d840cc8172a75304cc8eac4db008a052a0b9d1d302e6000a403c1d327691e4e35686f082e71d840c78173237e1d8402b91ad220e473c30383d709f60ff440388750eee403231cc037011505ce3b0805700f601dc8e791ad220e45d427d8639006e04cc0b980868ec3473c9d4807100de015c8df8607238646b41eb91d48b5b17fc24a83fa82e71ddc43a87930efe1fb4407877910ee1d841eb83fd02e60fe42d680fb00294ea68e191cf2766441a008c3032779000e001910723a600449c3c3dd0c1a10f420444f183b64ae2276c4ed0a6e13c23c3c06b275100468e98003220e066400842298c0e01ac0e983d701620a2c9c3876d0ed21d843f6884110ee203c3e2878707fa08440b881028023004411453c987f6202e0828789101508a611493c8a78f151c2a0850c8453470c8e783d700d208a49e351d5860613ec8ea83fca72f0ddc1524229a39e4f2c03483d703b6183c11491cb05fe4e5a9e5c06923860f5c11b93c7a37e074c3038303278e083a9cbc4fb27864e5a9e4c18d23591f363e687bca78f1f1c3f6880f278b13ec1fe53c3808a136c09983f102ea1fec9e0c8750f254efe2d3859f276f0c0c10753a9a756404c047c1d3011d4d36318863ea69304cc0ba4139809e04e2998c5c10b8600c2979c3d7061e4e448ead3bd20274ea4406501180be022a807c5050aa140360ca808b006e4622439c287022521b60d9804f01d9000e8e98011000521ae994808c909f017c9d543278d620e0a192c325064e0e0a008c01123aa176c8e5483983b608a23fec779010d1c969ce872387de021a355c1d300ba023e3029348811b0234000808e8cdf0c84114466b87aa00ec1f84003a3a6004400144d78d5a1c8436540118d224772001d1d3269a000c8df805d09ae470c046877910ee1ff433591cb07aa00ec1f884db002246248ed830f031646b2008c3d5002119ae02e81d30ef21df443b88410ffa1f1410785ab0c0a476c8e5801180760fc49ce84db00224764176918889af0174046877910ee1ff43be88410f8a017438391dd23b619ac17f830309ae142c8d6466b83a6083c30093b6800718340ed800323864bcc11a91ad0452016c17f8321011a476c3bb84fd10ea1e4c0ba81330c7306548c440038006475222ec79d0f51000e0ed800308ba4ae2317c2590705135e30686f70d5a472c0bb91d888bb183431592e087df4cc43fe428f836a059a0bbc03b2739004601d83f1273a134c8ec85e70df1000e17f81db0c1a0f74383870d23ba476c8ec8329064a0c9c2f386ad235a173402d808d0ef21dfc3bb88770fda)) (q (ReplayFast.packedGroup 6 0x2b4207829923de019c336924d09f6181c1fe880f0f8e4dac143820c8cdb103c21e923d0cda496214cc06d045245ac0248873016a076c14c924d07ba186c2788031044e0efc1638199065d0a660368873239e498c114916b009202b420780b523764394870806909f617fc1fe8809101a4aec42c88af24b250d4307923d23c6089c2f1804726320a6422d80ef26b20e7c13e48afa63a48f2439c22922d646ec43988af23de08cc11b9438915f103ca1e91e3115e493421e923d24b217eca1148af80ce02d403684fb0c0e0ff440787c7283121ce114916b08fa01b402480b523761c3c92c9267046e47bc033830310e61f0c3e28797101a1a2c9318601115e1a5c92b931b25c2493298dc4fb08320ff2457c5c10b861834018924d026213ec0ba487390e60822114c229230a22bc91e942900da010498d943b04ca50fe8f1943d847208f4a1cd439243150ee0cc81932432469c26d943723c608f4a1cc70f24b150de2f19313256a0fc2a14c06d017e02b4026923d23c609fc1328cc926371094215841324ae50a492c48af817e02ac457924d087648f492b847708c62aea457d1bb01560fd427d8513158108a645791bb0326469c099803d0326469c23e80970156028420780b100c24394870931b23c61c3c92c843d286a493411491eea86b183c2f494339072089c10191ad040122be457942aa84b0dc414048af833200f48dd81330162018490c931b23c6013445780ad00e601c4926942523dd22be90c91bb045e08f48f7833124b20c0c2fd88aea63700f405f81e103a2099416a827f113e078e98d81e2a70f01cc9c35431809a07f2a17c04507aa04cc8c493a8a85b01cc3dd542b8326469aa14d2e32499509e19b8331060633eaa12c607033206340c9921923764fb48d35423808e175c310885525764b9c98c931308b609749c55421831a46ea336c5fb263a215442992bb022e1fe48d381970312486433691baa83f0664a0ec70f24314c9e2fd932688fb066490c447788ee14e423e526b8c0e01ac146848524d5501e0229406a837181c0358117283321cc10654178cae1a72a0ac2a10c2a4b4a8e7c2a1239d4d769ae92f28efb01a43be537b8f4a06ba412c04108c612a4412882325764c5c9bd480b80ca16b4148880aa8270b0417954118c32089aa07c2c92601503612c85cc82131a1c2ce41078212001c08353fba62e4feaa05c29115d54ede9db92f2a583176c058804104d2032c9609318a8131184988540789b60fb2a02c5650e4d500e30992c88cdb019c336540190521e6a9ffc56109d14bc603192f0a64f4c9c9a244d78d5a135a9fec56308e54fee429931ca7f3054c09e52f380824bca9fbc5df07e14fd6107901307f94fce2ea8868a7e30d9419a47658eca0412949c28b25254fbe022939ca7db13ec9be53eb89b64d529f4c78d0f294f9e6f281711b614f9611b807101594f7e3058792a7af076c30a883900620b1c09e47898b3e4c623b2c7890ec94f162b393bf89d2151c23a53bd89b62caa9ddc4fb1d7d4ede41387fe880f01cc20353ad80e621e2428c13310a14e8e22a80bca72b40248058550a5470efc951539186ee0cd2457c1d3115e083c3b487c4a70b118c98c537ba632167c1fd535da5624c72993d32726394d5698e85d5008a215495d83f0a68b018c9f2532f8bf6083298ec5d50c414c0e8099306a5ff09841698362a5e7118c988526ba4d64bfa066c0cd00614bc69848607051649aa949c105270a0832935c80f0f8e08328e7c615044d46263c7801490fb186c20548798c1a102a43bc605263921d630c935c90df01749c148698bf64622432c5d10c4116862ff85a090a301ac9bd48498e3e49aa423c05927c9210602e8806907f019c9df483b80d64bca41bc3d7272100460358010906b074497840f58e3203d2396c72d260506b60cf81ac837b06840de41e583a207920f1c1d103c507a60e881e8835f067c0d741b1833e06c20d5c19f03550fae1ea83ea87db0f541f643f387aa0fca416c339252506fe0d081be837706840dd421183a60842104c1d304110ff61eb83fc841b074c106420b83a6082a399c7130e651ce638987388e6b1c4c39a43f987ae0fe239bc7130e6d1fe621591ce8f631fe43d847a58ff21e9240bc849108d1fb642488168edb1fb43b6477f8fda1dfa3b4c8410ed12036420880c8f3321043cc481590d220523f3c8790fcd0d8e43c8362902721e4409482990fa20a23efc87d0fbd1d9e4328766904f21bc41347d590ee1f5215fc877057d1e0643b87808ebb21d43ae45b190a216c2299c83f0a6520ae41d8532905320d429947e7906e14ca262c82d09891f5641484c48ecf20ac26243638fce0d8a15fc7d5057d00563b380148ecb1d9400a475d8eba00523b4c76900291db63b68014a613181c035848707f516b603285aca60f01ac9de433387ba0cca427c421109d0bf61ee82fca6031c749aa41e78bba079a97fc06b26894b9638c92fea5ab161498352c58e364c0209ec1a502791ade38e86b68e7b1c6c39e47418e361d023a1c71b0e85089e0ed8226844b076c112445987be11620dcc1a3037108160ec82048407076410141ff83b207fa100c1d90401088e0ed82228c771c7c31d472b8e321caa394c7190e511c9e38c872688170f7420542cd83be0b320fec1d903f91cbe38c872ea01b) (q (ReplayFast.packedGroup 6 0x181c008912b00ba437c87182d1056e0bac8d39265026618b4346840f24ae022c1fc87790eee1dec241847f0f1a045c3e8814b02924c1c10682b909be13541c48309061a0a243f4476180ee473a147d471032a1d82066c04f051e059c95080cc8ec34864a3e80112256461402c926723de52048dd83030ec152060c39470a8ff05ac3b1547da47a0044216912aa8f71ddca3cc117108d51de3bf808ca8eb00dc2168298a8e701441005471a34e514492c926723de00448958037230a01648e59344a8df1a3492b5451a8a200322f0c5e105b602143da81e8856f014c15b546d87061ac4166428f809e0a3aa35c227235a20e2a34c07b063e20e2a32c0530bde0bc41015267802244ac8c2805924ce5192a33c5d72879499e008912b247a10bc01d8089271a216498e85f9249a499c30f800d0d1e0044225807f001a18549705465801a516e92c94518d16499a1fcc0112256107416880890eee4c5c27d83f8a89f1f4415a54478bf2108c01c85d7027150d63bb93170ef917162e285b50da14dd62eb85f50f8e50f2931c03500b20222457c05d06390036a1a938d10b24dd4931800d24b217d4457440d845a1032a1ad3750022023489553a1806a17d409c538f81161de4973943ca6eb0044895800d086e496298dc45b2631343608e935290c718843e4c85909234e34046448b8baa04e69c78620820f17d42428d0c801b00448958107249a108491e9263020e49342ff80112256017c00690df21c600ec9a580890916124424287790eee495c95d92e7022e4c5c18e83fd23de04e48f185e3287a19c61f893190ab613042358815105504e603b90e521c2168c00c81250221041e0069263002244ac87290e100f2512492b81070002016c02e91bb23de10cc0468779257648f409c91e30b460144029916b288e469a09cd44924ae0044895843303b601e41ee94590ce245ac8d380b50271041e006807927b2041a339c2650569041e93180112256041c8d38037010a1ddc08b831d23de1de495d800d2892495c03c90e521c248f4a23916b0ce2478c02885a28ce3004489580370b53178c14c4107801a512492b80112256513c1369263001a512492b8079002244ac04487790eee1dec95d81170fa20c748f785a9020e45aa2d4c5a900a6478ca2c923c8b534394870923d28b2478c2d1c2312869041e0068079016a041c08c431d8c024e82083c04f001a0a1c15a825d020b06cc08e9374801b498c008912b230a0164148800d24320b442d18117262e1e1405991ef0c1e08d42d48105015e02c48b58107249a01fc2788227063a0aac12886710366013c07980eb08b604ac92b944f011212a4413877a8ce346140069219002244ac93185a3022e02cc8f78235262e0164083924d09e20bfc307807f257246ec9e091a7026605d427992c88b53122424a9257249a01fc97145a3801a48641688011225601641e3c77701090b46008912b006600e401b91e3234e0ade11d85e905d2080a006c01122560034136c03b24790036008912b24c60164a338777262e041c006924c820f4c6c2d640b38c022102007c2d728b5003693190e321be0a44008912b28a20164a3387790eee218c3bd87d128ca1e140838105001e003405992e7056a0adc2d48387078e161c39a887f110a1f241b187af04da0b440dd81e90602168c15f45a98ce216a43395465a4c61224a32843924ad5146008912b24c60a4402c80350162519c3bb8785020a122424a946528a2495aa33c011010a44aaa32c011225601649318495249a1eec03f808523de1ddc30081171081518e9c68084a8c301f43dd545f88b651762f19318a8931834a24544d8c0200d4a26545b8bc207a2a2cc5e32709515e0af82f6a8ab114c31d545385820cbaa28c4392499513e008912b085248f2a26c2952705512e99c820ca88f0044895932d288e4932a24c43905f9511e9719257288b118ca0354438c36089a996c5ff00be00d4242932ca657016499585aca883106c3104d0d9a1a0feaa1fd31925621882a0dc06d023602d4a0d543d807e0994989543b808a0b540f4542b80ce0c0c107536b8bde080a0f1c2c1077e0cba008c1e3014e0042439c4e7045314d428841e3a6d621cc03981e323c601341148203284716cc970422990e601cca11936b03c6478c026822900224b8430d861323de498c34e828d02523364a1485b3040150a61cc929ea8474e1c439541f81c211da114c87300e6103ca0f8228a843057c940541f885648f2a0cc17b02794dae0f1943e90e749340088121025a049c8c2925722d6019420c848710e5258e2f4820090e7209491e47c7a5ce215431041e380220484a108011024e461403081d103c200448b5827f007e09940588193234e04cc052819924320b544b181e28f87011c2f1829905aa20143b781e888fb0994a1b429989b60fc2114c7bb24b100460c691bb045245ac0248299230a0184008924d00e6507c92c843d27ca21e405691ef09e608fc1459219060608243e18797269250aa008d1bb05324614114916b00920fd42898873002247bc03893e5015a4964119941c80230184303936b101e1f1c008847ca6d713ec1fe931b882648f2439c40f237613ec8c2806110e649642fc83fd10124aec91e87f9285521ce8dd84fb230a10fc92b866d890e2d0214cc22922d601248dd806d10e6) (ReplayFast.packedGroup 6 0x76c01883dd0b7211eca858f6320f2426402095152032080411782311e5a4304217805f2a3317e42455515a0f20104132899908c642c4808950d8d1a43024b2d0790bc6099402083dd2132259411b8f2d082e5432808c8a107ba426483c8415106a26544b287b901524e348088f2caa1714f42a7847b07ba542413385dd1332542c7aa8f59008e54547af85f9082a545e3e38834aa2b14f42a7847b04ce2664a89d50b1eaa1184a88c68d1eb9542e23384652a1641c2a87c68d20e9543602f938eaa171a3c84555098b720f74a8482691332119c2329071200a41b44508201045e08c478e9075084612e44ca55099eaa3d647a585db040208bc1188f051ebe00ec217805f2a0f17e409c55059ece3d8c2e8836b06fa0a040d28373034e3d3c153828d2a06099c7a581d900623d541ee8f5900d610544345503834a069c4c48987006154061338f4aa9ff3d540268f05085e218a07ac569073a03d2a7ec0c9035d53ee10994f986960922a4fc15f06a2066a321c6430c9e17328d3c4a30aae03240d791a7293d53de2f584e68fe71f8c3f954f58e3e53ce31b8550a9e307740ed82a4a9df12b4329856d098e536c273926d260953b62bc8713033e15643f354eb898e13a2a65c2f1299553a612b82aaa93f155ca4f54e78c9a19042e654e58d7e1b142e654e38b7e16cc36854e18896110c30692c8a9bf194c23d51e38762478aa6ed2b70b21536e31183ff088153662a385410a21535e2bc857b191d53562148427224d534e9189117086a48e2a68c2130551533e1d1872aa94715c4a5154cd82ae0be2a65c5ef0409532610a8240855b0d2c10c824085530ab41b882a8a98f194c23954c584260cc2a61c74d298319f4a5e54b18dda52c26ffc33f067a37faa5fc15909d1476e10991db054d52f61e18742a9771aec76247578aca1d5a112c619044952e60a694b7899e04f2a5ac397257952ce29b8510a963060419754af876e161c39b54ad8bda08023abc757257952ae17686cca6c31c4c36e82bd26c21cd216ec25f05b952a608081bea5b703dc96d54a78bda07faa52c5ef0bda1cba8f1c57923c5528e1d192bca9430d8412f82dea93f113c235549d843e4dc2a4dc6510c8a1732a4cc3ab290315fca40549787561cd2a41c3a12905524606c9490a92b09441e182aaa92707b41795491819e00c2417c54108f11dd61708775105d523e36b8169066152361038312837f0ebc2c081710dbe06fc18a948b8fc61eaaa41c5652905522633e83c3054e521e03b82aaa49b07849265485899604f2a41c7532869520636d8734a8fb09ec2f68202a8e3055c17b546f8e4209f2a2dc1ed05e95146263850ea87301dc01854358caa4af2a0ec657282b038414053f7a506126a9fac3b70e6a4ece93c81bca75b185c2025329a57a499e31e846aa4cb19a439b52598b0a05c41fb92d9037d207e39b881f0935495e1bb827ca49b02fc13f47ed8fda221291ec3bb055548663708734a3df0ec48f1c6dd0e69473e0a381b0a37706c48d3c8150f41461630b91d6a2d711642a8512b82d21b5c19750e584260a92871c5e903fd437e02e84210c0e022c99483fc8b4b178ca1e44918bd20a8e0268200851f10f49d6426d80b202120dbc2a32875044e023800f256a4e72066c04f02ce068c0db8550801b514400640118c0e0832006c0112256496408991e3001a016c02e805f237647bc926840d2839003692c826d249a437c8d3811323c60034309828f00f24f44008912b006e12449c688590eee045c3bc80cd0e1e486411691ef03a617ec9978621050e16940c791bb02661d8c0578118a1bf49640ca941c84db0044895826d002244ac92c84230bf212443bb93170efa49642fc80112256108c2488777262e0ff42798117051e46ec86f91ef260e4cbc17f828700ea4ecc0c250df8226478c066822d28711246008808b22550b4601c933328cd044e008912b0226493402f944724b1044e0f080cd051e0034008807905a245ac05a82450542044a168d259001a184c147807927a20044895803903c20334a33824b048a1ee4a0a938d063e022402d91ba854712443dc40cda8fa0044895800d051e1d848f7805d05a2478c01c80890ef24b9c066916b287a178c91e40cd819a0a3c86f8079016a044e08e8112853717ec0dac5d70c410336a3e801122560034147876123de017416891e3007202243bb81170ef24b9c95d90df00f20f7487290e1050e0a8c14d820d0b3e50f498981e922d648f412e82cf016a51d498c83f1234e116c269804f01e603bc0da813b0199437e926800d28b60a3c16891e3001a1d848f7801122560174a2347e980f246fa168c00d002244ac16887e9081e46fc9268423083a51bc92c47e98fd2469ca329265002244ac006828f0ec247bc02e8011225648f4415c03b0e491fa6006923d28b60044895800d051e1d848f7805d09bf00dc31c83ef0fc9135602e8722890713849fb447f89e60bfc9fa44518ba61882168c01122560a3c03c924d05a24964211800d0ec247bc303807523760fe6a1a808c861b4aec02e81d3007617543b183f1263211442ad849b0ee620aa184d43501150b46006828f0ec247bc03c924d0c0e01d48dd80112256017430485e905a24864316840f275d0b4600b85e90402097414780752376080c167800d0c121d848f78079249a)))) (q (q (ReplayFast.packedGroup 6 0x103c1f98f5888bf09a415a87cf10ba4f3483683f38c360bf209cc0330a9e151429e854b2a0204e415a87d3271a0234042840f00be1a9207cc03f06d60df414083f32a0203e469d845f1e2218fca938ffc8c7f0fcc69d845f1e220dac1be8281007e03e4a808033034e04e496988490ef61f44a7f863e90930234019854f0a8a14f42a5840f010a017c02d93951faa060443e46a585fa4e5209cc5f30c36183c804901500be174421181388c7f04647be445f8bba117c69d836b06fa0a0401f83f301f218c4a8081a703ce1edc42f87d10c7e53fc23288491e4a1a94784484988be0dac1be8281007e0fcc07c86312a0217740f387b710be18fc23287d129fe1ee415a82b9051a21249c681a7115e04647c648af834e04641e2803f0066068c45781cf0b363e8a457c4b9010a017c96b8f889093069c7bf90330d4b0494087445f9a760dac1be8281007e0fcc07c95010a7a15142a7854b109200cc7a58f050bba4c4c3d981172a12117c4578f4e88bf18c47a585dd00664c4c3db885f0c7e4b9c42a87b9271a1ecc0e8801d003e546c7af860f1eaa54541ea845f0ebe1a9431485cc88bf17fc7ac944908bd546e2fa84370c4154261b5837d0502069ca928cc29a770dac1be8281007e0fcc07c95011a763d2c2ee863100664c4c3db885f0c7e5454a828f410522027c6615505834e546a69dc53d0a9e00fc23d836b06fa0a041f980f90c6254040d38d3b0bba079c3db885f0fa24f3431f951529fe546c7c354ff85220ad269dc1a7200a119c69d8ccb0522026c0878f7ca743026456940f9aa02153c29e8f67203a03e423d907d08ce332a07cc5dd1ece079c3db87b90f06200c07c4d8382323e6207ccf670066153c29e847b20fa119c69d8c3b263203e404f8f3081f3153c2a2853d0a96105c214842f0196427485a90c501f251247cc43f3807e0dac1be82810a9e068c29e854b00a611ec1f9907d1ece3f142338269171e332c0f98d4912cb051c2748d7a87e714f42a7847b007e0134019836b06fa0a041f98d831eaa3c142ed89651e9e089c2f9860f29fe3d7a6c1c1a704d24e842338d3b1b060464a904d839a7615141b982270c321d146c186691af14e861348f1d2a0a40ac113861b0c1e41b483a805f084617449d05505851a330a1f9c053009a00cc0f9950504d20fcc78e95092056549e146860100ba547615a87cd0419542611890750bea10dc3e4886487e709a40d184670bb64f3469d8b8f1a922184146880326320fcc0a38fad1e1608c42178fbcaa0b01340198f551e0a176c4b28f4f04623d7c2fa94fe92cb069c146860100ba08343e2938d0232117e1368f40807f0dac1be82810a9e06941b9853d034e117c01f81d903c224ac018847b07ba2594a8e82692a123d9c7aa8f591e9e5414153828d1ebe08f43158f05082e26c2a8ec3dd0a7a153c23d837d03460dcc7b190d720f24264a8e82a720760a344da80c911e954762ff8041045e08c479690c1082e017c2455011a01e4c724b2c36b06fa0a0401f81a7034a0764018853d0a9e11ec22f8373133225947b190d720f2118c45090b12022540c09282aaa0230a440928f9292cb0dac1be82810a7a153c0d381a5007e11ec0ec803103c2117c1b99509054e547201fc45f06d60df414081a506e6069ca939501133200fc15582a703b600c44b29515024a22824b2d501034623c47b19019018e259201fd501034a069ca8195292a3a435c80c828d007e40ec0ed803112cb40444b290c0aa3b540c0d38119034a069ca9081db2a3a00c2a94d503034e3d9ca92c29102323d02a80d5252a023d8aa93c54f0a7a11eaa92c26504d24062a90d52105220a2c81f55218a9e151429e854b1efe0a347cc550b834e04624e2d02b05163e1a495c1a5034e548222fc45f06d60df4140950b0a9e069429e81a71256099c1348f4b03b200c423d8f5507ba16e47ac8201138a54547ae8a33090e10447a08a17255e548e0548514938b09a41ee8f591eaa3d3c4e2806b0c0e4ec4782803b082e4e0a4e2cf4f06fa0dac1b9853d054a3d04145868f257a27129c1c1a702320a1c9c15521840207642dc803092570dac1be82812a16117c29e854f08f624ac9578999024a5452a8fc3a9079126660d281a7132e26640185515aa2a11942308f54aa2b3d74233907093370484957492b86fa06941b981a7054a540ca8e8031133624aca8a8996aa3b26744cc892d2a2b04047c384671e814ec609192ae93130494957445f86d60df4140950b034a069c22f803120f20dac1be82812076076480c8f6304ca25842e1854f0a7a169423d87b3132e045c23190b1113a262484c92e125c602a41224989834e181c035898888bf0dac1be82812a1640ec7b18663034e0f7483c90990082181c035845f203209942f1931327621eca22fd03b07ba4264035860720f201042dc81a70402081422f90c1047a3cb420b80890eee4ec608b8989900e126e10693b11f25117e81d83dd213201ac303907900823c041be819d03460dcc20a85d52a2a5474401880d07e24c6497983fb07fa156c22f84c10afa1f9c40e849b01ee0a2c15288f501922622a8ec06b0c0e069c3e28859268a0834a208f93050e42c4a8dc123021d545683c83dd2132105430f903b00d60104796824905d20bac0448fc121b61de495d8482aa17153c0d2853d034e) (q (ReplayFast.packedGroup 6 0x422c20490868e43001c38787090e06404429e854b1e323cd479e8f39081317ac20486ad0e4252ac2745011800e023401d87030e1217543bc938d257621641f893e109a643bc80885f90bf64b1c1ee868721fa4dbc87c50efa1de43cc20490eaa7bb017c1fe42f185e2059a9b7c5eb0d5a1024879904b266318cc99d52c7a14a42a420490a0a58313ec5114ce7834a069c50f8a230061259628892c88f9f07dc13d445f834a069c2e4936e83ff06940d3933083d70c1467340f98c1e18b201fc40f12ca07ac98c4007807e00cc1b5837d0502153c29e80071ec611ec83c80f91e5a0134025950120323f040ff87cf013a41a4858843f08be4302834c46315a51f3e84c87cf1f264ec48588463082235b23e7d0990f9e104c0968ad08f9f42648588411090e35ba0ffc00706d60df4140803f20f203e4796804d2a0214f42a7847b1ec607fc8df809d08762b4c23190b083ff001c01f80f91e5a012c7e0804d2032540483c8f630066435c2d281ff0f6e1f443e790c1084e42c4a7f93b11f251f3e003803f01f23cb4026901920f200cca80804b1f824f640ffc4db286d03e6003836b06fa0a0401f90791ec600cc3e7901900a63f0407c90c1085e07fc8348d7b21ad41a6a8582a120d240ea6bdc5f527d507fe003836b06fa0a0401f907900663d8c3e7901900a603e4860842f1f823e4c02c84de81f341e407c840f082e1eec84c40f9a0f21f3c80c85e91f82020c07c87790eee4aec3c6811703fe35ec84c849b207608c4307862d21ce1a5c221449b834e181c420849a9af73f0483c81a30a7a152c274940709b6118c85884391ae203245f341ff8bd2002402e903b046207fc16791d48f9f16943dc938d1af643043e7909900be105c0444d7b8b4a1ee49c6842f24c602249ba8f9300ba435ca8582a120751f3e2d287b910064e349ec926328b23e4ca2490b083cf016c04240f9811a09b42108433086e3e4c84c90b128924302003c03f06d60df4140854f0a7a03e400387cf04d2079c23d8d7b013a4b1c45792c12a2a2b4a960c43f087641d4960906ca58f09a42338ad29af7152c29e804b09d2153c23d804d0f9e09a496384671af64f74a2791bf1f694f760d18b8f06d60de40a38d492743066417952c784d222bc963951527414b1e8df906d2a1e4b062ee85f9083e4f720f3c36b06fa0a0401f80f9000e1f3c96092c7237e3c84a318467115e17740f392e710aa1a3479485f9083e1882a31c00701f200fc1b5837d05021f3c96092c7237e3c841348033289e22bc0f387b70f06032c4c48f08819702c4065544f8a9e14f4209847b1ad94f763e381e6a58f103c01f80f9000e0dac1be82810f9e4b044c48f090d4a3c72960c26906d60df4140854f0a7a11e4792846515a604bc960886108954b066b687e908323c82430c68b1e791f963468f288f9f00cc2a7853d1e0a0134025847b1eaa54047a58f4308be3d7c34695151e863d5429e854b09d2136c6bd445f906a1ee440187e4800f03e401f8033000e117c7ac861310c23d7c2e892c10f9e1ee4970938d081e0232960c03300a63d547a1842f0fca332ea3b880490c303e4003868b1ee5117e00380f9007e00cc3e98f5f08be1074a88445f8066017c044877925764b9c22f8f4b0bba1f3a22fc05308bd1f3ea8093131e9509ae02f81a702320a847a786072705001e07c803f00660dac1be8281000e21843e7805f04d61f4c7c7950b054240dc3039383082e41d23e9c05f0ba2108ca83426b84d641d420b86a484d7174421185f904d6498a3e7c0330fa609a484a8ccb0ef21f3c15a82872a1609b47c44ccb8ba24aec8368467085e4c623e9c54f0a7a184c970840f08f61f4c4c492c08fa709a46658287056a498c9c687d2a58309a47c3846709722b4a665c0590d4a41d4665828b265e4ce49314ccb80b241d481585d1044e4e3c802822d0e1e413a430d51510c2153c29e8479000e09a404180f9007e00cc1b5837d0502069c569812f199642b484887e9081e0464150903320d301742fd9382999709a40418ccb089635b2665c40f086a1fa484a48618a9e14f423c800704d2020c1b5837d05020fd4a8a8ccb083a2182665c3f5010642b42118861888a35b2003c0f9007e00cc43085dd287a1ee49c690691faa1774a1e87b9271a1edc3c1826900664b042078085000e0164065846519954b062ee943d0f6e1e0c134938f000e545406550698d1a03e27eac05f0109332e7c687e92121218607c8269007e0dac1be82810a9e14f4665886103e608ec23d95131fa925960d18b8f0a7a152c4b24fd59a920dac1b9868b07a6357c19f9068999709a407c836b06fa0a042a7853d08f6544c66548618d16409242ec1a705420462352c46725810fce28892c682732184401931881f30df407c8287007e0dac140813900660fcc42e8f05009a3d54a808f4b0bb61a9269dd2e70f9d217613482b50f9e217497393cd03ce22be78e804d20090fce2a7853d1ece3cc4134847b20fa119c9d0413986fa0dcc07c82a705560a1c01f803307e6540409c85dd0d4b4c4c31fd44f0f6d0fce1be837301f20a9c155803f00a60a1c01983f30d4a4f7431f4849856a518c3e9463f9eaa105c31f46a58d4a02221f9c3f3011a1a963bc877b25761f4415a826908bf3d547a185db28e90fce02f840f0c7e117c1f9909c8c7f) (ReplayFast.packedGroup 6 0x54ae2089074aa372c9c54280c915a1544e051809d28b329e455d80c9155d4cb61be83732a3520963c08824a17b0994802482586fa001c2a7853d08ea09ac1b98824931309ac04380070a9e0df40d283730a7a069c0ec804d08ea00c42048781104b0a944c490bd2a421a1499690371efe40ac20d848700ca2092996c60705163e1c208935d1f1d42f64da89b908c6266e2438f8693133d3c7a088a7890e0a2c4dc47819336021a204c3dd010e3d648368463118a04841ee902f06fa0dcc1528f89051626d2135c087034a069c204909107ba09ac2d3c1d9009a00c2135c26b20663d74043837d06d60dcc13d910704ca04841528f8d0516330c04d9502881340cc043826b08123d74003860700d6069c08c8f8d01624a4c24a90b508fb1a1c85e440986fa0dcc09082a484d74abc8198f5d010e0df40d2836b06e6069c1528f8d0516229c4518031009a09ec88382651591021e23e84091312021c13580070d2242f2135d32d2a2a169c204847d1312021c0038781094251642318f5904d6360aa2cd06d090a1a1483e4d839b063d623c0d32d13121e047ac841d08fa001c2048087269617fca2c4781881211f44c480870b4e118c996906d083a1e0400353b984ca40922d3c5a726594ed61a88240a65b2624204847d2a26021a2d3c9890b4e1074214906c8ffb1a1484e45a79312169c3fe8f589b0712147b347fd80be54547aa80890ef21dec95d88272632284c2cf8f67269609ae243826b1e81169e204847d1312021c00380350b4e34fc83687818d0a4ed22d3c47d0812262404380070a9e151429e854b0b4e4e549968b7e8b4f169c01a847d000e10244c480870a9e14f423a93b90ffa08c4817805d01121de43bb8781022e032c18e8d82a80f41f4a038f86a773017c23e85a7006a10244c48087000e022499687790ef61e043e880cb2772360e1188d82a773153c23e853d08ea069c55d93b9025d501e3b0902a9b071a142a7837d0a8a0dcc29e854b034e0a9c6c153b5a65a41f2875c05f0e45284e24284a88b4f02343bb81170ef2099401a847d000e10244c4808714264ed499685a716ff1a1480e45a7a65a0f5c95d825d006a153c0d185450a7a152c23a868520fa4c642cf85a70bbe4d2c875848728ee3e647e29383207e08c45bf53b5a576099412e854f034614f4804847520da1a141ea9319213a169c2ef831d214240bca3b82311f6a2dfe5bf80c1280d284e23e84091312021c2a7853d00be01748179009046211d43fec4431a0d021e2a781a5034614f40d38f5f1e5242b484a8035083a0f5c02f93b5010e099480a81d908ea111483a8be31426285c060803100a63ef43fe9407a5761d8c0a183ec810f3d7c79490ad212a4ed402f841d006a153c0d281a30a7a069ca03901503b211d4222907517c635b450b803100a607dc7de8e1b028e021c1f783eca80f4ed402f841d006a069c9968089271e43143bc859f0f02032c7c7938302320a8481b53b588c641d24c4c40908fa501c794898920ea069c0d283dd03b600c40198f5f215a34fc80a80531f7a118c21493b49a7f10a469f50d38d0e434aa03d3d9280d543e216843320e1501e0d381a507ba26240ed803108fa001ca8986911ee602343bc950f257642f4845902508c6014ca038fd0aa274f4400354458302066a9e8c6911e7926264c493d91312001c34293d11e2a11f44c4837d06e60a9c798828d1e4a3c142a7853d08ea3c742318cdb0c56372a9e8c989000e4f447a7805d288a54540448777022e0c74a2cc6851ecd511e0449339063951169e8847d1eba10a47aa53d193124f649e846738ce640128e5c05d23960c729e8c47d1312001c342803507ba06940d38cdf03b200c402993d100ba02243bc87772576045c18e90b520fa51147e253d199be069c0d283dd03b200c4029903320563eb423193b5811a1de495d940699bf00d466f903320563ff469fc5a5256a516266fc03500ba02243bc877725ce045c18e901d0b4a41f24c4c47d08123d7c79490ad206e41d402e803508c610a404487790eee4aec08b93190b3e210410694471f1d11f620495072a523d7c8628f29006a544c23e8989206e017418e87bf0f8a4b9c9c68089081e4b747c78cdf03fe014c83a85a5202926261ee81a5034e076c30d803100a641d480a85a50f724e3466f89891f1d337e9e8926288fb1024a948f292a26541c23e92dd1ebe3e3c862907519be4b5c81b4cdf80b210b4a26447d9f7a14f42a584e91ebe103c83a84db08fa40540d1808d0ef21dec95d87d1280e337c06484b91515337e0d381a507ba076401890c5276a542c7c782911a7e07bc66f447d806a11f2a89c4092a52541c1be8373212a544c20495291e52541c8628f5f034e108439081191f1d54a63498006aa4b3d3c81f902f0e423dfaa8dc2a72a15545601a803b1ea9544e4c482aaaa2317fc9a5550f8ef24b9c2d2908aaa1312bc957484d909a0832a83c689000d5406210842d20d952ae01c80351e9551de02994ca9017045c4208f8e8813202c2049463886e10c4792480b881210dc4058006a89f032456452dd86fa0dcc0d3811925ba0bf2a23c2872a1550de83690ef20094dbe01d848aa1fb3d2c7ac90ef80be511a405c6951e791c860588495101510263908408a0233cc43438f3c8813001c38787090e0614f42a5904f2106))) (q (ReplayFast.packedGroup 6 0x1c043803f014611f43448695115e08bc9dc812d114122be1be81a306e60a9ca82952111ea540c06489b488fb069c0d280a900620f740038087007e028c1be836b06e6097413d822f115e11f4836902b0d120a9c83e9505051a1f347c348af8d120f7484a903706fa0dcc15390c52a0a0a347c787cd892a26e223ec3dd06fa0dcc34482a72a0a54844d88415205e3e2484e93450f9a53fa119c1a7034a02a401883dd000e021c01f8f591eaa1a247b386930bfe3d7c20a85d50c42214c98b877d031a3d1a054c007010e00fc1be836b03460dcc0ec81db04f61a2434a82a72a0a5484a8188f3136603247b940a3814600fc043837d06d602a40ec827b12c2102411982652762076c7a7837329e23d0414589668467068c47685c303b23d2c0648975112e12bc970823312e102a61b5837d010e02a4026827b014600fc23e804b025a22bc7a18265155d22be2a5853d009613a402688af081210ac26d80a11a1522be1b581a306f2333c5bc81472742331223ec04b009a020c29e854b115e3ea409684e909b62afa054c1a5034e02a40184233882a4022054c03f010e04b444d40a38146541c01f40a3814600fc04380a92762028c862837d06e60aac7c78291014643147af803f010e0df41b595052886089c7c7909503fe1254026827b202a099469e40a9a18a0df41b99037054e0a340968ab0814754a401fc03f014611f4003409d8bf24c7201fc0870152076c0d281a7046600fc11b822f013a0f743e3c09f0061027604e9075202a4254231804104ca178c9898411256a4c6204ec54f0a8a14f42a58999013a4bcc9ae88050bf21dbca339394813b41b480285f928ce175c3e3403f807e262404e89998836109c836409d931200fc05480a30c2a089c14382330cc6081c04e906d280e17e403280b1090e4f2204ec1a7034a02a40ed809d006208cc2a7853d010e11d423188c5014e285a04ec989007e02a42a7853d010e11d4051876104660df41b5804d04f6027423192f30ffe2014413876f0952519c7be848720112626054808703b6028c30a81a5034e0f7401880a125c1027602681a30812544c664403f800e02a42a7853d010e076c23a80a30d0a1d84119837d034a0dac0d3907508c6010404e83dd00620134025827b202a3ef413285e3007e18fe2128d6c813b3e3c83a81a5034e4254208848714663acc599809d006108ce051800704661a147af42338152028c11987611e82021c0ed8f55034a069c213863f009a00c41ee8f59090e286c495c0a7119118fe0ed8f55084e3d040d281a70c7e00c41ee8f590ce7121c4bc463f9eaa012c7a1863f0cde3dbc2fb93ea8c7f012c7a18f4b06d60de47a982f305aa33a404e8ab28467021c05481db1eaa08dc119822f1ebe3d4c7a5809f008e175421381a50346069c01883dd1eb217e4a20885525764b9c1f881e9261a134c16781671e85028e04380a9034a068c518863f046608bc33980a31e963d7c7b38f551ea6011c2eb842727c2215495d92e707e207a498684d3059e3d0c02581668147021c0548a310c7e08bc339836b06fa09ec2a7853d08ea028c4958989081209ac2138a129313153c04380a90a7a076c23a8a310c7e0dac1be822f04f619cc05180071312026c4cc8ad49257425480a90c520ea121413284631af1028e0ed81a5034e0f7430d803101464b82339cf5d20e242d4856910708564dd231fca31010e02a40ed81a5034e24ac3398f5d215a26741ee944300620a1c02691070c7e519a4ceca310ce642b485a808720e23d740d39091082a1c844db8f8c8ce7021c054837d06e6069c339804d03fe2712339c087015228c4495854f0a7a076c23a800706fa0dac13d89890096267430d9443050e269c3399069013a4b82339d075200a19cc69d9466934f3d7c7aa84271af526762a7853d08ea33344cccd831332118c834809d1ada10442139094933341b4242907c931306940d38031133216e42e38661133a1a842518753134d24ae12e892b19b62622495c04d1255336e2048cdb084e42f67af82652029336e0ed8409034a069c66d826b07ba00c40258d7b04ca405480e85f526b935ee7af8f671af63d0a66dc409034a069c1fa8a131e963d7c7b38d830bc625e468481070062019404e92af1e81284e1328463202a40749db8a129463021c054837d06e6069c11b860f138b089c15589b7824204424c4cf5d04ca441a204d0bd1ea902a605492af01520484043426b8a9e151429e854b1eb209949ca40a9931209ac00380a9081254843428781104a519c3dc880325e62712412cf8f051640da3c0cffd05163df2204c0a906e60df4152836b131209ec0d18409130e23cc064931513651026135837306fa0a943c080870a9e069429e81a708ea1024412803081530dcc1be82a50f0209ac0438f591e9e3d0414583dd034a069c41281ff00624b844b380a9114520962a7853d08ea20945748aeb156212840518ae6904b027404d8cdd19b2128466d478184d6021c1be81a506e6069c4128781054a28c47a78f41090e0a2c66e89b715d6026c0184a3186e60df43c082a50a9e20941b5898904f609ac043853d083211d4a968463146245cc1328d6d013a41a28b9cffd22e63df4303848701620a2c9e44a31834a069c018899914620994a97c4871ef954b68028f8720560994243828b1a79) (q (ReplayFast.packedGroup 6 0x106c02b807700e201fc7c98f2d2132121c33988991f263cb484c907900764cac86b868b21cd226684c8487093e11246844673846243042fc934e883706147b1805103b2127c0d281a700620f7484c841b1f26121c50d8673045e08c42224673834e06940ec81851ec6014401883dd213219cc7c9441b830a3d8c028849f0a7a153c239811d26ad061605f81851f26339c69d8ccf11323cb40c28f93093e02fc69f90c1000e00d402e80890eee4c5c08b8779040e074c2a7853d017e11e40d1807900ea42647f6841b07ae181c98383fd047605c40b68c2716ba030c3b14d3f91323cb401a805d01121de495d92f320f134ee81d8077007d333e80c8ccf20f1339e44c8cdb96f23cb2667c8991e5a331601a8d3e913306147c980bf00da001a2d3c1a5034e169a0c2c0bf030a3cb444c8487213201cc0034899913240ec07b849f0a9e14f405f847906fa0dac0d1837305020a941458ba71bb2032469e4899830a3cb405f8071000d061607b849f0a9e14f405f847906fa0dac0d18083030a00fc140812f00fe226484c4185830a2de621490789463005c00341858162016481d81851fda00d493185ab8eee0a2c0814185a07600d402c843324c61de43bb92bb0b56045c10782ff030916ae2cf938520f106163bb931700b20694984909900fa0614285800d011e063c82e410383a61e1408b820d0412040c2d5816b0eb9284e1458ae89133121c44c49cf8b0e06f24e2c0792a15122ea31848b20e126ee85a831d206526e684e89b79fe2028c81f49b382e21b847fb49a7a5aa267693e83c8931322542448487213925d603f944291e712247b3489995122b540648b32912b153c2a2853d0a963e347cc84851f1121864308687007e015c1b581a306e6073c1e283d3069e06540cc8ab301523dcc0d18a791132225401a80850ef21dec3e888f31576195c55780c10ec605047e848f381920ae2430c6870a8a14f42ce4849952a153c1be854506e614f42a582ab157a2ac40808f8d1f325484242807f1f111f1e1b5837d050200fc03f807900ae1a243e39521006a21223f2d0fd1ebd1f1e01f80571e9e11f47b3441ba0763fb484c905d2162181c20e93ae815300fc02b8f0501523c2403b841b0f8e3cb413488611e2a11f479847c7a7a2106a3dbc6851e6111f614693cb0639106e01f80a91e1201e479080771e2a181c7828f2908fa3c9420d935d1e3911f601f80a91e123c1423e82870f6d11f678480771e5211f41248f0908fa01dc78a805700f23c84303820d0f821f443e38f2d0f7e4b9ca338f110bda005c3f2866d84ba19b23f2cf0900ee3c5402b80791e42181ca8e447d80ee3c5402b80791e42181c10687c10fa21f1c796801708f91ede092811481533c1401f801701523c8403f8f1505161edc3f28f29268a1f043e887c71e5a11f623e82b48fcb00fc0548f2100fe01f41b980f706fa0a9478a828b0f6e25d40e98f0f1e0a02c402b801706d61f9423e85e5198609ec479820292eb3c3c78a837306f23c6447ac32b0606335a479c2cf0a7a152c15b82eb1e1613ac79a84dd026600f44dd88afa312052a3f2c7b7007e02a4790807f1e2a0a2c1b980f706fa0a94782836b05023cb41348cc28f6f00fc0548f2100fe3c54145837301ee0df41528f0506d61edc3f282811e5a09a4564812f0d2e3cf23f2c7b7007e02a4790807f1e2a0a2c1b980f706fa0a9434286931e623c94097848915d51f1e13482b48f6f00fc0548f2100fe3c5479493450f7e4aec12481951e161fe478e466d86a2081223ec25d0f8d02a61fa80f7007e15142a580a91e2a01ec787850f09f611f4792812f0cd911f601f80a91e2a01ec78784fb0a8a152c1fa850f1e0a0df41b5847d05223cc434482811e5a09a462081011b0d11f601f80a91e2a01ec78785450a960fd428780f706fa0dcc23e82ab0f6e13ec782837d06d60a04796826915b21a3425c8f29083e35ca3e3c265295a3c423dbc37d01ee0dcc26bc689055511f601f807b1e1e13ec2a2854b07ea143c23e8f31092a379223ec03f00f63c3c27d85450a960fd42878aef0d1a3ca420f84b91ba102a601f86071e0a02c402b880725261f142438495101a3c9479880a907fa4eac2798f390d1a3ca43848f3509ae3cf2054c41f0fc9028e27d90de810f00dc0ca8f42807f021c01f80ab014500fe003808701460dac1be803f04f607bc0ff81f103b2117c054864b0b9a0f7411c823d045e07b40d1854506e60de42a5818d03264b2c119832b0a1e2874483893d139e2784673814702e23e9a01fc087007e028c0d281a708fa0764026823d00620f740d281a7025a08cc945447d810e00fc05181a5034e11f4204812d113a22843e3447d88fa0104043803f015223cc47a845b0b4a09943db8783019622ba47ac54f0a8a14f42a5842b08264054971939491e706942a581a7025a4a2c568804b0812099496593bd1f5122be043803f27623e1c0cc818d032600fc2a580a9259610ac20988af09b623cc1198f8f237e4b72479c087007e028c1b98379046e0cac9718fe104d6414c81783031aad22be7de8f7728923ed223ec087007e3d547a5847d1eaa06640c98f530f863d0a23ec42b08263d7c9718f588153021c051809f015108ce23e842b046511f6836841f20e908ce20990948153001c01f86930466069c0d280a90062) (ReplayFast.packedGroup 6 0x19cc244877728f240fa15ccf8d1fca3d748198673006a02c42d54109804a001c31985ed004e184c2e6807900fa01fc02b81091efe3de47a085fb006a02243bb938d022e21649c986211f3e174c3568f9a8213015c339877b0fa2001c2f680170cda001c0d185450a7a0ae41e28109039d19ce0449263010d19be01f8017000e17b4100825d06e601e41be807f054a020c337952115621f1c097466f807e01e40038689025e218224dc0510935169e348902489ff0df41b9885b290e19ba26fd3d302e905b60b690ac893717b413b82008127068c0d3803f01264d5a249c127012200fa246c017009200fa21cc06126910fbe2389356861b0a5424a81ffa7ce31420b6d52b2129024e32b80ea800f07fc04990b1000e3cb421d9099087e43042fc840f02da1fec98b877d1fda1c3c0c8905c82db07fc04990b1000e3cb421f90c120f205b480c85e3008e103c14c8fc1032e333a003c0072132017c83c816d2032011c0ff840f0a8a152c1868fed0a1e022c0ff8083000e111c84c907902da40642f18047081e0dac29e87790eee4aec98b817707e2213c3be90db09a643842ff85e70d5a4f7c86b86cb0e764af2186c0072132017c83c816d2032178c02381ff081e061c7e080cd85320fbc31c4007a0f205b480c804703fe103c003808b061a3f040b6901903fe41e42f18047081e0e042a781a5034615142a5877925764b9c1f881e909a60b3c0b380cd1461001e1868fc107ba015c02e903b030a013c003430d82da40640ff90790bc6011c20782f199960a620b6c16d002e0144003416da0f207fc2078093216205b4860843f08723cb484c803b00be0bc4186946504621234045430d812642c40ff816d218210fc79684392132017c83c803b081e3f0418682310c72123681d87770ce6045c24d430d82da430404990b105e2152c29e84e90bd20dac10182eb20ba1c1c87086ad0d961a5c95e42f1812642c40ff816d218210fc79684392132017c83c803b081e1c9486d416d99b605b479692fb199d05b683c85d503b207fc20781a50346069c01d816d21320f74018805709be3f04045877925760fc40bb84d305e2436a0b6c5f920f200ec2ea81ff081e12340b6926326964e3424a885916f2435a0b6c0bf03fe017c2fc907900760f5420780931e0206747c98089269600fc3bc8777271a01d403b8117262e21647f6903b27ba4f849bf84ff0afa05b4186448d80be41e401d81ff081e024c85881a3034e3d8c2468f93023e03b4a84845b00ee4c6408a903b0ff60a1c2d3448da0f207fc20780931e02067402f803b01124d2c3bc87770926123495d93170ce24f7266dc70921b5333e387905c878f02c4145810382060f1a0ffc1ff20f1169e08b820c883700d493180b102061dda0ffc1ff0b4e01c4796803b00ee3e4c03f90990836015c04990b101121ddc98b85ad21ae333c2fc950c999f07fc2d3807f213201dc7c9841b00e23cb401d805701121ddc98b85ad21ae4e3442c8b79812642c4346931d2181169e20d81ff0b4e3cb401d8b7920763cb4339909896f340ec2d38f2d0076106c0ff8057012642c41be837300f201f47c982a51fda0a2c0448ae70eee04ac08180b11ec519ce02b860701463fb403a8f93270221022d3d03b083607fc1be854506e6152c036807300de3e4c15290991fda143c14584fb1ba1106e20d842d1e5909b6145830304da4ce4104441b83fe01cc209909883ff001c04990b10256106c86090790baa169c84c91bf21ae07fc01980491e5a10bc339931908b6333a339d079257621549f041ff883643042d39099237e435c2fa83dd20f217540d281a3034e07fc075818500620bf412e903b03b23e4c80c8063052a011c33945a78836430483c8415199e41e422d83f5083643041be836b034615142a581a716f23cb402480eb031a09f47f6850f2582169a5bcc5d500762de498c4ccf86fa0dac0d181a701da03c4028827c96f300ec875441b800e024c858841b25c6426409592af1f26125434690d68837024c858841b1e5a4b8c84c803f20f2105c0958b288837106c00388a782520124056441b86fa0dac0d181a7047a00fc13e8129009203aa0c2c1a5034e076c03f80308127024c80c90790bc6011c24f853d0a9e11cc20d8f93030a3d8c0d181a7114e3cb42148059011222643bc825d257603cc02794751f81229e1be836b0346069c024827d01e522662f18047109b4ccc9894673909a4c4a20dc093030a3d8c24f837d06d609f408e854f034614f423980f0812706147b1849f0a9e069429e81a703b2014420d903b0ce6024c018907908e60f749ab909900d6181c44c811b1e5a00ec9c14899830a3d8c0d38051034a024c0ec803107ba426420d903b06fa0dcc7c982a5114d024e0498b791fd9024e44c90990ce6106c81d837d06e605a46678f93090e0a940499336999f01b4796841b2076226484c860700ae19cc0c28f63011a1ddc08b820d050e309e08e811496f3226484c8673083640ec03a92f11f25024e1be837301ee121c1458081054a024c6e6489980ae19cc20d903b030a3d8c028849f0a9e068c29e81a700e601e47968f9320f211cc01d80f304ba0a2c9ed80888ce7336c3398073113119ce0c28f6300a207640d281a716f200c220dc41b0ce63cb403885a716f30f7444cd07908224262339cb790837))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c35d8fc90bd61be2336c6330d5a17ac99d429b811a000c1848051009e007420d8107271a2164336829b271a21643bc92bb07ba001c81581e71f5a18cc3098483263a410c2fb85eb208e1ab42e6429ba71a216414d466da00a3ff42bec5d508a317ec31043098836041c1ee81a5034e0614184845b08a215f404487790eee4aec08b9311200a40ac0ec8847006201e47c3457d834a069c02b805d006207647fe44518006106c184810707ba061404181e1048a15f4044805908a202222bec45b0ef24e3495d885926220a6c8154451834a069c02b805d00623dfc08e88968613041c1ee81850836000c0d181a701e64d5c12e8309106a1ee49c6808900ba016408e8f7e8613001c0d381a301e609dc1ee81851ffa01742fd80890eee4e3408b8859108e4cbc98e83088837041c1ee80030106001c0cec033007600e401b818503390c267c38287138906768028fb10bda126c13b820505d20922083c003000e041c0ce8033007600dca1b8fb10bda09dc10294cb05d2420c385904e833b067418480070836017c04487792576114422d85a50569114602f80890ef24b9c00381a3034e03cc12e8277106a1a24883441b800e068c0d3909108e20fbc08f80f31f12097413b8059201202243da8834833b0c240ce87790112015c02f8059083604747c4419d817e001c2a781a30a8a14f42a581a725764b9c228931108b603cc12e8277106a06749ca4451800e068c0d3943720da09dc2fc80eb269604744cd441b834e017c02e8059205e3e24150810e8613014402780bf06120fe63bc808c861350dc97392bb000e17541f884d3033a3ed4804848303d2428416785eb011a1b449c686ad10b242942fb931c833b17541ea819d00be17e4044934b0eee4e3498b885907fa0fe438a87171dfe07443af41078006041c184909d20da10263e493e0861302fc0ce805f0bf24d2c04487790eee4e3495d931710b20ff41848f0320fa0fe62be85f90baa510498c844f0ce10c260038495090a4f84877830900a250da184c2b50346069c7c380ed01e6047c13b9106856b11c48384107800e068c0d38001006600ec01b907d20da50dc7d88277299603cc84184710ba6041c83840b3823e4aba051c05d002e00cc9c14087a8f60222001c03f00ae02cc001807700ea021c20480a3056a3d3c8178fd7006a17e418442b5807e000c03b8087016610240519515007e015c0448777022e4cbc146803f00ee01d44dc40a3807e015c7af9037218a00d4a234087800e18cc01f800300ea01dc05980570d121a1c1fc841b2152021c143810d084200fc02b80b3000601dc03a90a9056a3d7c7a780a30bf24cbc35681171ed6214c22842b5807e02cc02b80830a9e068c29e803501121dec3e88475088a2c9c54280c90569106e01f800300ee02cc01280270106001c0d186430b9a17b43288445081209143f28b7d1992032468343f9800e1a2430883f9212a3d648178fe12122429401a843527024e4a1fcc0a3006a0fe421090371fd220ec86743f9884602243bb931707f23f5c7f288771fed0fe62f9877c81473d7c7a38f4f1ede108c41d4087800e1a1c01f800300ea01dc05980572152028c01a8f5f1e8e3d3c21185f9275e021c7a940a3807e02cc001807700ea001c34390a907f240dc0518fe887f316fc00386870c6600fc02b854506e6108c2fc8089271a216434186210e82174c35690f8800702cc00183f9212a00fc02b80170836001c34390a888373d647c4909d0cda513420d95248cdb10bc836441b8522001c2f692630ef61f4415a825d040208b4387905287f302cc01f80570836108c2fc866d00f60fe401a808926961ddc98b866f0efa3de2337c03f00f6001c24384950cde3f943448ff08cdf17e43be43f98bf2108c1fc8f468cdb108c01f8057000e19b401a8f411e9e16849788f670d123d72336c03f0846015c003854f0a8a14f42a580890eee045c3368f7f063a3e643438fa28cdb108c01f805701121ddc08b85f908464d2c2438007268a549434490328b57116c2d2c5d52631106e0038f8f1ebe108439090d32189000e059803f00ae52ac20480890ef24b9c001909504d620d48044003807e015ca5580b3081202243bb9317083617e49a5800321de0f1a001c083000e1a24877952f0005106e01f8057295602cc20480890ef24b9c80a8f5f0b4a41d2204c421086e42521e3cf7d0b5a4072168c49526950426344800682071bb428b40b3807e020c003807f00f202cc1228103025e21844244103810600fc03f80b3048a0dcc03c837d054a015c0038689020640dc7fe8f4f021240aa081c03f00ae040c862901d1ece41f4084c42f05a1040ea55933d007e015c18e87c5271a02241e382951986102421790bc816700fc03c807f00fa015c04180070cde09240848689020602cc7cb8f8f1efe4fcc7c340b38ce61ddc9c6811710b2079c42380b32189079e81b903f27c240aa081d515078e040c217902b1fba211c3e2938d03cd040e08183c79f1e10bc7c34109810600fc03f866f04920dcc03c837d054a01f402b812f02120f1c7c784351f190f1e08184351fca3d748198035078d040e7af8fe9206e209401a80b10205042603c807d00fe015c0848f5f1fd23e3c81b88250835042602b807f00fa01e415c81092a422bac2d58f7f1f2e3d0401a91ca8b57) (ReplayFast.packedGroup 6 0x18049d7410784da041c83889bb00764e02136c1a3034e407483e80391132022412e877901e64aeca2f41078346069c083825d01e6116c136831d0f821f14413938d09520224244803b1f0d09b67fe902b00721c8ca2e410788fa3ff444c902a806b033405180070006020c1be8373007e009c0838035030a01e413682a5025e1a14a908cdf15d623cc7a040358146033401f810700ae001c00180831eb200d40448777022e0ad403b902f05730c743fe42b586fa0dcc7c4812f0d0a42744c482ab281509b605180cd007e041c98a8057004e000c041837d06e6061403e8079054a04bca8a80890ef20f1c15a8f4f1e8e3d041368f52856b0de41b9832b056a40ac7eb8f7f07aa118c05888bf154251fc58542b585d20ad47ee82b91ef10f1e01f800704761a1442442e9a09e3e0c15cc46314250ad61b98379066e0c0c136832b1f0e118c585410780ae009c8488f5d030a01f403c803520663f9415c8f8d04da415a066c003020e033401a80070d223dca083c0cd007200ec80280070006028c066803b0346069c13b82d101e603ac15a902b25e204747c340cd80be028c00381a3034e0334174810708e20fbc08f80f304ba09dc0448777262e0f1c44c8f870b5a41f2083c2e9019a017c1fa80a30006001c08382d107f202243bb9317078e0fcc44a89890b5a42d21f9c05f01121de495d81a3034e4d2c1f985ff04ba03cc22d945d20f90fe603b8d0c85a308c424d410786fa0dcc1538c2705a20fd49a588951312041c8194309804e4d1a066c00700061a1402f80890eee045c01f800700060c24066807b07f217fc34890f287f3017c0448777262e4d2c1fe83f909f63fc21fcc49509f63de2184c05f01121ddc98b8117007e01dc03a82d107fa0c2418e84fb1fad0c2601f807700ea26da168c5ff0c0e40fa0dbc0070d26000a066c3f52a4a548400840a3802e00fc028804f0066000c003837d06e6028c168860f05d2033418482ab044e08d40db805f07f2120c245808b05361ddc98b83c6891741f49958f868907005c01f804f00663f149958f7687f341849958f8285374ccc14d41b7a0da3ed480481b720a50fce3bc877725ce4c5c1fd859f0bfe4c4c80e4309802e343401f42f1890a5442174c0030d0a001a168c2e90146001c0018685002e40ac8178417006640fc99685ff05a23dfa174c0a3000e000c06686930d0a081c0198017265a041c7c48f8d24d63e5a083c05d040e02243bb8117262e0c744dd93092139033634980cd082e10a484840cda0da107483840a3802e00fc001800701461a4c02e860d00a2013c019801d002e007c00385e52a1e033408380890eee045c18e86851f89041ea87805d0c721de43bb92bb022e0c74a3a8051000e178c5bf40cdaa1e01740038fb1200a18e48e585e10eee41f484181170c66173435690870c0a21049c18f868147000c00b803f00a2028c0668033020e0674046877925764b9c174904f0b524002174c017007e014400385a7000e0a6c348908a836f178c0db429b8bc650ea0cec54b002e001c2a2829a820f000c05180cd020e18340ce429b846a4ae434284ff07e5067600b803f00a2013c7d48fb10bc600cc0018007034602343bc92bb25ce5174989845b04ba1a140788017007e0df41b9811d055618ac1134107802e1eea066c0a3002e00fc028804f006640ac7d68ffd0bc60bc2051c01727b2000e0018437000610b483a408782560fba001c08720ea00ec0669037033a4254001860700ba0224051880b0eed000e04380cd206e017400190750076020c0038107011240543bc85ed093609dc10292bb04920ba41758fbd090643220cec087019a40dc02e800320ea00ec00381a3034e067400b8079020e3e3c04490150ef21ddc13b92bb022e03cc403845b0f1106761ee8087000606940d3819d202a079e0ec80510061067600180cd010e40dc02e9075007602243bc92bb0bc6041c02782991f790336043800320ea03341ee8185009e01447de90150bc602343bc92bb28e9033683a803b000e068c0d3909500be033480a827700a203cc075845b08e20224856877925764c6408e859f1f1e121c9a540cd80be41d4083804f1f7a178c02f803b0199041e83a80b38bc600ec0d181a7011222643bc825d25764c6c07940878006020c003810707ba067414d80870166001c34490708167000c083808707ba02cc0c280510cd902ce00181070536021c059902b07f20174044952103cd02ce02b807f00f20224815947b1f0d021e14d81070006001c0d181a7061202cc00b805700f2021c238868901e6097413b808911321e040f34087810e40ca059c3090536001c0598689206601742fd81092706021e0438f8c81670c242ea829b00060fe4a9080b300b202240f3c777271a045c42c932f03cd02ce7bf80b30837017443443f9810603dc95780b3023e17d4819805d09150c26001810707ba0614027829b000e1f243378fb927c21a247e240b38a9e151429e854b1f3202cc85a429b820e000c20d8309002e013c028829b07f2217433687c927c23f14337cccb0ff119b680285d720fa17d443143f980a2013c1ee800707f240147d88f870bae01640448779271a4b9c42c81e90c420b6c2fb85f52106421c336907c87f301440278ccb07f21f2497385d507e2134c003931d0bee1fe47d48fcd03d2)) (q (ReplayFast.packedGroup 6 0x35ee03680ac9ae7187c12448f381d223ca69fc1ed04850d86263937885270d8414983129a770694161928699cf07dc0ad82f899bf0cf45e74cdb895a505a667c6cb05ed309e19e8cfc96ff159c239483b8c5620ea5bec4e126a92de61cc837705ca09ea518c37706d20df44534a1386ee0da417a49c583ea26ee055824a9373053c01849b7858a1ada4cdc2f505ee014c1004999858600c24c4c399250e4a8416285cc92d3159c3e184e691e715bc0dc48af89360bea420c6eb108121de15388770555229e950940d070522561d483a518f5218e1d3886290fb01e4223487780ee20e2431c3a51b6d2186162838290bb0f74220428385060bea171c39905c51ace35985cc909307dc13f42e384fa0b8c1c1416382c606e2423c6810b99210637285cc9077084c0558248906f132427348278fee0f22412c67d0c561a72405c5810379201e1d481bc8fcb15bc3f247fd8cfe51523f2c39f01d206540dc47d583da0ae417947d184aa18ea3e0c62b0f811f1e0b8858103751f0e2a3847285070ddc14147c181561ede0f6824a8f6b094413e47898cee19ec2e64781875e49623bdc71325f1067620a819c810b181c04247798bf621923b3c38f234d1d5e02e808a8e470e2ca504721884e4d720b6c427264d0336066816c8e2f0f04a5842ad812a0ab238ac4c7297d19ce2b694de8ce3161c9fa466f873651c2336c39928b50a6602282988c730f6c3b3460587b61f52262c3db09890afe0eb82be89270e3c24944838b0e120a1fcc3b107f102a603980a88bc3011ca2e401180d600420bbc42d02ed177e03488368b531c0c9a145a7872e1d5a2d0c571299d124611e849089ff01fc43e44d7876e49ec93b8587090606ec36b81690a21124e2af94fc891b157c1e4929129f9122e14894ae89070edc39a447d873a057c36382f688e3084c9b843f98afe48621f9c563096216721f7c58724f649dc0dd83070e690fb63a792c4878f0dc41b2827c86bb02c401e88ae86330ec49524317a5ee1cd2174c3bf21c90b46227855b0a650ae61bb836703da09f2136c2a7055602d4a1c426b8732495c17a41ff8cbe4b920f3c3c30cfa1cfa0dbc5eb2661067601d9518830b0c641ae83168213017499740a98876229a042c77d202650aa02bc1a5034e079a003d1750419000e003837d06e6000c02b81b71e120424792826b1e3a10940c28f15054a0a2c05480851b9902a624487b6810b000c02b81b71e12061478a828b06e60df4152826d1e420f7413580a9000e06941bc81a7057202140ec849b047600c403e84011e1e0cac0ff40858006015c1368f2106e606dc1be8185054a3c2478a828b05720674042807d08023c3c66e8c51055a4f9a042c37306fa0a9404281950481067678e853d0a96067215ccf091e2a0a2c1b9837d054a02a478e853d0a96013c0cecf0b09d2136c6f141858006015c0848f2504d602a4003826d1e423c7421283dd030a0b440278f111e161f0c0ce8f1884db09ac02b800302123c940db8f090152001c243841925e23c541688f111e3a3c9420c83f50a8a152c2218d09046a3c643e18f0b030e3c3c28793ba84d7015c00181091e4a06dc7848f29086209ac790848700ca17e41fd93fb1e3909ae001805702123c947948431036e3c241ee826b030a3c549938f1c84d73c947948431002e3c74225932725ae3c52084c007036e0df41b984d7000e1a4c135800300ae06dc78480a91e52042479882910bea09b479083dd030a013c78e8f0b056b10ac9f5426d87ea107c24a84471b9909ae0018057036e3c240038f1500c63c543448f1d1e6208cc3498f28846717542158868836f000c02b80a9000e06dc00b8233023e0fba119c00300ae06dc03c8f2100ee3c540038f25083249ac80841b78006015c05493530006015c08e80a881470d4c120409381264244212906c8127104c20c907080af124c003848d0126025c02b803f014601cc11980951571028e02b803f00e615142a5806f0a1e0dcc038837d00da0a9400386852a42028c11e8ab0814700fc039806d06e601c41be82a52a42028c5738aef15d60fdc1354057891a015a083c18d0a21015e02b8006819b2664848841520e102ce03585a081470df41b58ac9156208f413d4087808e178c9894085834a069c4b389690061015e0d181a701d600d632b80ec800700d4a8080350146000c041800706fa0dcc1ee8185010e00fc03e8079054a1a14a9081b7025e212457580b300ae10cc85a4057810604bc1b9837d054a00fc02b8379063a1f149c6808506562b8c06684891fca0c0c82b40cd9ef20c0c7c14085807e015c11d94ab010902ce8198f7f091240fa043c0352a1e001c0518086806b001c0018693019a028c0018007006a041c13682d1201241b4059805700b234347c4426d819a041c01a80a3000e000c0d181a7205e0174136849b04ee41b411d80f30076414c22d80890ef21ddc95d811707da4c6404784d30bbe4b1a136c107019a40bc02e80070006402401c80890eee045c15c4107806a09b468683dd01460614083805d00b23dfa083c3dd014606140d381a504da00c40ec80350006001c342810684db00d4001800707ba028c0c281a3034e015c03e80790d0a5484083849b04ee08ec079845b04da00ec04487790eee4aec08b93190b3e1a44106904a84db3f74815907d209e) (q (ReplayFast.packedGroup 6 0xda417d53cb873207e42f3827d04d60ddc0ca82faa793147c2928e9ea77b01d403b8f9aa7772ba49dcc2b115a54ede2948ae6a6eb4dd455b53b58aae3a424ccd2a113320e0a69fc3511a7d4ece40b85909a5b147c69653b18a4a14a459553af8b7e16cc3654f9983b2077c7cc53ab8a4a32d29d2c1ed27693e662e585bb1f314e8654b82b115314e162bd83a90f4f16443d381bca7070e941895381933a06f29bfc5290a4a39fa60ec5251939306e60e82b118354de617b86ad199f3fb4667537595620ac455746f78b92170437b4effa4ee49ec12883bf1dfd059e011801702cd4d762e485b90da14d5e1d583a9197d1b56a5386d508ed4d3e2b493050e554d2e35d930ca6370af498d431b87060c6c152534784360922984c5ef0d99460e9848e468e2b15ac38a429b80760a6a8bed1830e1e45f2945c5ed040904469458e468033006400b8110a687080c01185b705991ace94686b30aa11be637c8740a67b1634a5e533986920f4a99bc35103e6027c12046b58d6a0b3218ac3af06294cce2b492bca39f0e342ae91cea65f067c0d08b72a16342c443f50df82f2437a479c39f11e54cb61c69174a18b0efc862532b857a4c32993c38505c114be1c283871a9d0a4e93b82930a5e47ba98fc617263d40de39c89cf206e0c4a98dc24f07160d8a98ac5bf27493c261df8213076e161c2388f09065907fe1d081fe8fe70af41d2909d0fe60c4a80ac02b004a4052988c1f104fd3e5e3148f96a61b0e3484390a0a1fb0e4c87e53098d763bca3d1c6b10d990eb61d682bd0f454bee3769398a5f3382497bc38925cb427496ec6dd20d14b6e96d8e17067a382296dc33f0676395a96bc2c906594b1e10983bf1edd4b0615e82dea573084c1df92aaa0570eac8154fa38dba3e8a165c199048900a638e82cb0705006e014801b01d94ad693d92771dfd4abe1c2925885270af414952a58c561a6a949c79d21414a2e19c8e76a4ff07bc04f824aa4cb07640ed8242a10f051c8435263809203b2107c5fb041d0a4e38986dd052549661d59219867e0f228e5c6530e4d469e3f79277290145d636e9174905b05a436b882ca3130f7c82e8672a2eb0ec419d82bd0342161c241867126c2220407b824d0fc6523415251738d5a1bca895c3bb21fb0d4c1e950f986a63de27b1c3c11ec543ce30685cca1d718ac22550c18d724302873c6ad29c61bca870d0e105d1439696a8d88a1c30ddc2384f119e2211c286fc2c708e1436e36b948c8edb05040a2876ca1af087c15250d3858e0e0a864c5e90405431693d92771e060ddc77f50c183c20b7a85ec5e904fd42d62568476a1631f6416f50ad8dae4e62850c38d0aba051c0d6509d874a0f2277fc3b71dfd1f1e1d787c6a13316cc366431582e2160418a948b037542562f386cca1230eec1e950878f3e0b82841c28104fa01449b5507d80560074076507980a2013c179506d8dba1b7c77d50699fc21fba423c67f108d3fc60d98ff0a0c3008400b80eea0bb00b400f80ea9e4b07cc79243ef87620fbc3cd50578b0e0edc0dd5053873a1b1c2b4872ea09f0edc1f749cf876e273a808d011009a0bca825c40f0bc1411e1ff8448a08717a42f382f8a07f0eac2c183c924e647ba81dc2a70552095c93f5037840e40ce33180f7055140be26392caa057209c39b502583ba076c153501da95e0edc2c393b2a0330aac153807726a5405608894f0a0230bcc7f68200a013085c154462f8e3e18ba802c4c72003159c273430b8762161c241830b03753ff60c9824890c31c744304ff7809e014417c4f3185560a9430a883894774b5474c4161873605847984a37946e28ec0184ff19fda51cc1794f038b0e0edc93d92771e053fb617985ef05ed3fa644287389fcb15b4329872e9fc349dc2414fdd8c560922149c3ad24ee1f7c14981729faf185c3794fd185821c5a7bcc3bd1ef13f361d983b5197d3f2629a84e89f8b152429d84e89f8319543da4fbda5220f2240fc583103d3ee6036807105493ed60be949c9f630ddc173827c9f5b1c641cc82e304fa14f4175872e9ed70e640fb8f6a9f531d2c1e94fa787321b1432d87289e131b5c0b48f089e0b0edc2c38f05295d3e8e36d8e749f3f152c2a2850e9edf0edc7b74f9b85820caa01ac03504f53e6636582f49f2f18942e64f938dba19c27c7c60b0de5043e03680ad0032043a7c6c581076e0fe40b88f049f130ed4a404f87827e066a7b7c251054a4aac07b86631ede273a7c1c3bb1ef13dfe0fc826a9efb01c441c4f798e9e0f4a7bbc19305e53dce125824300e24d927b7d279295d3d0e1e18f429ed7038c13d41638ad6058a112c2252512088c03d85129ecf159c9404f638dda1d127afc58319553d660c08f589ebb09441ce86550e5e0bac13e4f59840e0cc27aac6d709051cce1c48387172d0a4e14987329ea7057c17c4f4f8dae198c39c4f4b83da09fa7a3c53529813d0e340867f13113d0632b827e9e7b1fbc93d92d51dd93cd694692fc9e6307cc1794f2d8d8e13b2792c15b05e53c8632992e48e23187c3884f198e8e305a78ac58324c93c460c694fa904f209c4434f0f89e2144a785c17f0802144a784c4831e0b49e40dd4f03890644ac0dd447b8a6e151c23d4f0183be266277fd4af25b6273a6f2c46723ed378e29a882e9bb30dbc1794dd18cae4d626c1c3ef104d) (ReplayFast.packedGroup 6 0x14441058fe3051a500c7f9420d80ce50ac9c9820d063a418c83382871b5d44c6117818d01664c5c7ec913122061df48185131831a08bc7ec823920520dec1ba832b0a86152489886172092144427e83070156397a898c3dd0e3e1c740ec85cd0bde44c2380c6130d0502ce42987fb047208bc11e85d320b640e438090970f0e08f4117823910a6174c81c87fb0e02425c303806b21a244fc10687c5101a4d0427980b30c22450a059d03906fe0dd415390c7016649ac7c890af024604528a1c71d0e361bc289fc23d21a208bc81c871f0e360a1c14690c71b5f184434145d98bb2136423083ea8e0308f411790390e3e0dfc2a683810a860dd429d854903b20f7483b870121a24c7c2e785ed0bde07c427390c3219a13649ce83eb0082116c2308f61215e4e2c21d82a51f220a2c6e74701847a08bc11c83dd20b61c7c38e837506f6076436b832d1b5e17342f78701219944ce14386829b5f40e4182837f06ea184c15390c7051a02ac6d745d38ba615f689990290afa4142899c3dd0e3e153438e83810a8614ec0ec9133263e1734309913f22831c14844513fa7c21c148785135a1b24f8483d51338bda17bc89785fb22631c2c822512f90ca2cae38590dc8ba7174c59591038bf217ec8184b2b90ca4c7483d8687211d1f4e387870320cd174e2e9870f20a9174e2e9870f20c5174e2fc93e10c421744816907b24d6423c34a907283cb425c83b84171e5506c62ea85d32109004625884bb0d1e1a340789167036212ec25880f100221a3c881406580d6001a008c4bb096203c4344868f096a470c0f2806516561f4c8ad914122a617e42ea80108fa703c459585d122ba450c2fc80118c42214c08b8011050e0452032c1e5096a470c25d84b101e21a2434787d300c92cae20f842b22991f4e8e187d280cb12ec25880f100ca45048998b2b0baa454a032c5d100ca44fc8988b2b80c62caa032c5d10bf201943108853262e06343be912e80cb1744032914316570a2c00341e5896a470c25d84b101e21a2434785a70fa6457489e85f901e2127c2eb862110aa4b9c0f2826722d907966b68b8d1ade07949898087089e157c1c68043237611a23e9c41f22b9169e038804d045e02b20d8c4bb09621a2425a849f0b4e108459580f115a22ca45938a85089e0e3c0ce855f08d2454c40c87d30f4a00dc0d84b2b896212ec347868d01e2459a2d3c4bb096203c434685a7086e10b48a845a7a2ae020c25d84b101e21a34344868f096a22e445e8ad1150a2cbc2b292bd0b4e1c9c1b28369073a2c5c57d82b115722b9c12286770cf60a94a3b93050fd244d40a38b2aa2af12ec25880f10d1e12d49cd915d096212ec34786890d1a03c48b3916d0fa600ec8ab40078bf6001a7f4c587076a4b5433487af1fd13d0e38d8f42907f0cf484e476b8076176c1f841498266010c0a4878b0ed6045c3dc883f03d154de133884caa6b54d4a9b911caa770de41b9832aaa7354e42108433249154e68928419223954c6a989249084a48a2a9bc42d245154d62098421222d54c61fa84192a614f3601c8088a683181c9a0413988ce010409c93ccaa67109420c9228aa6348c42099248aa5f099c0434827904e525aa6fc57929be525aa96c5470a72139aa95c58928a154a62b084e72a4b14fc2ce43178af20c5aa90c5612501515e160834528ad547632987470e4d52ae1cb87551e41529e1e1873ea8ab15642aa8a8b11122234a5594a70a52147c54294ef1519191e3239454aa331964361872eaa2b0edca405513870a4862a88c10127ed54361c681ac9e5b057c79654bf8ad652fa41dc34b1075067602f819c9fab00e47ea50df87125432812c34b21bd1ff612c87fc9e2b0ed478a437d86fa000c31e836b050109b6812826ca6c30ec49b0542782d2509a9e1c3d52785541e1c49506805306940144f7f8bce3dfaa87c38f035d54361c78d68aa17008400b80f2aa1314945b755079f7a06baa0cc14f2831541693b91e2aa0715e42bd8aac90e30ea44385439a8722a62a80d3f50c5953fe4228590a9fb008400b80eaa9e3186c2e6425b84b618ea205c5b30815537e9d98884862f0c5c2c854cf8af2525aa65c36f06ca0bd2a45c1d9291552f62b8872ea9630eac3bd54ab8ab22a420b1c39b02c5495e07681f724ae41e29fcc4cb27f1529e2ac8557150d12361c7848ca94319548294ce7873207dc6738fb105e552361c481aea917077413e54878aae15546ed547f8bda19827fbcff726d150662679418a8f714a44834be38a522f8a5d1c529174551e619b819aa8eb155c2aa8b34a8e7183c34e547183023e6aa33c26704ca4582a31c62525a54e7e2f5939f0cc1517e2f385e905e9517656f8af505622c925e6c6dd1799516e28f852519613ec61cc8fb0a89b0e74a72872ea88715b423954418ade11ca9fac1d927e901560f980549147228c158889c9d0314a4740543b990630dc2498b6681b7036c01853f985864fe2151c5ed054550661619418a8732b8c3e38aeea86f1b2417a54178ab2155c5fc530186de4c02a06c5571675502e26686e30a21501e2ac8555181537966f2920aa7f714a428f8be8a7eb076c12053f38f3a124a17dc36f06ca0bea4dcc04b1371308e611833d18414fae1e086e525ad4f9e1c4838717314f6e039804d01594f660268d7aa7a74e8454e53d186ee)))) (q (q (ReplayFast.packedGroup 6 0xa3466b4037806e08b4207939b045a01ec01b823101663c8c21b9096845b177c01b823100f608b484b85ad2126121c4338409213d219e34790aa8f93061c7db47bd80b61ef2116c037046208b424381d910d617bc2ef860300764334665939c8c071c3c38490648bbf01ec01b822d04620764837905120ee21ac2f786028b5b01ec01b81d90bbe17bc435906f03b200dc2ef85ef10d601ec3e4909b0462425c243871f0e3216b422d84630cc209dc7ad45ad8baa00ec2d647c9806e08c403d81d90bbe17bc435849f01661c7c2a6871d0a7618f4239844520de118450b933b0d39177e01b82310166177c370c49f0c3601fc43345df8dc218f42ef848700f600dc116823120aa1f2484b470180765022370c6e10bbe121c01b822d0e0217b482f87c98f9244ba380c6e100f600dc11681d90e0221ae38f871d07ba53c2370c07b006e08c438f871d03b2425c86183dd0c3621aa2efc48700f600dc11682310e3e1c740ec85f30bbe1b8484b90c307ba21ae2f685cc8dc300dc118822d00f6121c2f981d90bbe1c7c38e85f50dc217b42e683dd213e1a1c85546e19656417a2efc5df20a241dc301c70b2109177e2cf803b08c216b66659318890f01ec01b822d046202cc38f871d03b23cac78d8f2307ba186c2e685ef0e163cda1fdc68f1e7d01ee01b822d046202cc03d8f2b0e1e3c6a03dc421006e08c4370805f20ee00ec045805f0eee4c5c43590d10c06177c1fd8feb00f6121c86385ad090a3e4485790d50d2a430c2ed81391a1a3d82243c71f0e36185434182a11f22121c8578fdf8d1e4352435c71f0e3a1c6c30c8dff0de613cc10993dd0bfe1a0c86346e1884617e402f8037045a1b849b790508dc3067421185f910d64f74279803708461b847ef91410df71c7438d861906521bea370c4f30e3a1c6c2ef86e1211137fe38e871b0dc318643784037816637fc01b8f17205a10bc7eb9103263a215495d803701663c5c81686e122b605dc8224fd787ba1c7c2a683810a8614ec0ec870320924c7c2f78daf8e1241120d8c71d0e363f5a01bc0b3006e37fc0d884518e123cda0d8d15b0dc100de01b87c5271a37fc370915b00ba1ef40c5c709210900de6ff84370dc21c7438c915700ba37fc0d88859271a1ef402e86e11bfe21649c6831d02120a1c22893931fbe062c04480371f651146840871f0e3636bc84441b1836211428adc71d0e32455a807c621201e1d5a8abc2eb261137fe370823b20ee37fc0598f2b06a200ec81c805d0e3a1c6498487252199454e81c871f06fe0dd438d82a51f221a0c97890138c26425a6ffc6e1047602cc795842d20ed35ce81c805d288e431a370c0b30492189437049f78db643fa4d8cdff1c9a0cec70746e183b217a48798d7313621b84059871f0e3a17344fb906f0076404c8a1c429212644fe34b90aaa0271c7438d90132062429c35587c5271a1d5a4fbc9f70076105c89f914306f60dd4196871b0c5628bc4f0c6dd13c1450e824860710de43fc146868b21e144fe38e871b20271bc40c086f29e774c0c9a049f78e3a1c6c816860713ee422437886f309e60bfc6d8930720264f724fbd02d0c0e0dd41bd86d70d560c1419687c5101a1c6c4fb805f0db6423c1fe841d0d2e41ca6b9cd73136202cc0ec8f2b0bd2189478f90f31e463c5c38f871d0b9a44fc79d8db108ff181c035871d0e361bc423f86f2a27f3c5c1ba837b0dae0c14196913f0c56278289fcf2308223c9c898c6971e7d43ce38f871d07ba43ca7f7c71f0a9a0e042a1853b211241bc1ee931e93634144059824901663c6c7f79055082e07642f4862520521c7c1bf871d06ea173489882a720c60a344d851318d1641aa4d8c62b13613fbe38f871d03b20f746b9905b0bd243ca6b9c0b31ae51ef621787bc9fcf108c217906e8dc302cc12486250dc127ae84784171e7d1b860ec837b06ea0cac05982490bd2082438f871d0b9a09242a1854907ba145c1bd8375065618ac3708fe713d63cec8538417211127ae38d89eb060a0c3c7ed4fe79e2e40c420b902c93d727dc36d89ea8dc3150c2a483dd0a2e0dec1ba832b0e3627845118a2f0dc2419c82483031ff136c66d88f1f084241ba6d8c413085a3c8a104c71d0e363e3a059c22f047202cc207818d041246141bd83750656150c38d85490f0f143c37a47018e024152104c20904721f4a380c70b2145174e215843120e51476835870521fd0cce20f842b20dd08260c68208841b17bc3654209847a08bc81c823920b63fac10490970c0e064c9f68fbe841308f411790390166103c11c818d04120a3414590c70fd23e42104d03920b63fac20782090fd2431c30081931f7e4df427984fd06664342104d03920b63fac181837b06ea0cac207837f054a082c863820903263efc106860126fa13cc199420d8a86152486a859b1b6e144428e8db484171c7c38d8700841342bc7c890c7091236c2059c23d045e08e410580b3022e416c81c8209031a3faa104c71f0e36019ca158303063a17cc1049133218d082e0598117047208bc38f83750e360dec2e988552576063419591310bf64d14106871d0a861c6c2a48fdb1ef601b41058ff90f0e3f8c287806b0df60c743088ff28f0f1c7c2a683810a8614ec0ec83dd0c2e4c7c2f685ef1fbe3fbc7fa85d91fce10ec17e420b8a86152436b83050f0e) (q (ReplayFast.packedGroup 6 0x456c243461f90aa4aec09880370c3e436424d8f6900821fe49ce8f708c3f0f7438f854d0e3a0e042a1853b03b2187c30b931f293617bc38490dc8c3f214c08b861f07ba00dc1bf871d06da150c1ba854903b225d430d84f100fe21aca4d81fb25920a0413681830a21187e01b837f06da0dd4153861f0d2a0a0481e80a9051a0424797461f826200dc826828d0212336421d8f3e89df027484980b3215e0adc04e9093016642bc1ee871f0a9a0e042a1853b03b217bc98f915b21761c1482c44e18e3e1c64a3f42b78e1242e208dc06d02364d4a0c8ceb31466339204ec131006e1c6468883f50322110404e8191026200dc0ec85e9056e41cc38f871d12e617343049081090a342215bd0730e3e1c74311908f0b9a1a2c840848512f102760c88b2b026200dc38f871d03b2187c04e85e91e8a02742f482b7027e0644098803703b213847e2871d0e321b2a270c13f0e3e1c7429d854909de42e47bd84e112f6339204ec61f056e011409f8191165604c401b853b0a921df42f784ef19ea17e404e8b7d21710276a0492b1013933d685790cd08c2138468b477d8c3e176c15b8045032204c438e871919ea17e4310935510aa134c27092bb28121df267ac61f0bb618f415b804503222cac1fa8131006e1c7c1bf871d06da42bc2308d0712ee4c6422287fb0ffe013442f820104ba4d34863933b0502454ca0d90388c3f0adc0c881310e3a1c6430f90b30bda345485785f926aa134c270877d8d9642e230fc84f056e04fc7e2819107ea04c401b877d0c3e110426d8d0a8efb0adc09f8fc503222cac1fa8131006e1df47ba84e11a1625ec2208d23006e1c7c38e81d9093617b46728f608efb00dc2318d1709c2437467a86852199083638e871904190ade01b853b0a920adca3284e70ef93dd601b90dd09363db27a2c4611a0e25dc672c6230b991df63be8f45006e0644098871f06fe1c741ba871903b23dd42f489810b9a183c3049035054e42dc1468ce49ef71c646884f7587ea1c642228d109e8b1df415b8197032200dca3290b90e1a416268ac691217d1df601b82b728ca1df423084631a2a348c24d86911ee9348e2f48131006e1c7c38e81d921ba348c2e6860f0c1240f493590d89a4713644bd4d15806e06441fa81310e321104688477d83222cac01b877d1a2d33d687684851a291df601b8191165625dc0988d0707ea1c7c38e85430a92076422085e90b9a182c286851b1a310ade0c88b2b1f760adc01b87191a390ade01b846108c63f0c24d8f44833b1c1c7e74191909e33d40c585490a76139c67a82b707ea04c401b819d1a463dec6858447032e1c242fc8fcb0ff21fec98b877d03223fd27bdc4d909b63cdc0cb8fca9a47180c67ac2b707ea04c401b85430a76152483b884f09ce433426c8d0b088e33d47bd81890a1e3fac27d8d229ef7416c866836d06f63efc17b82d919dd33ee0c98fbe99eb13641fa85430e3215240c8850f1fd613ec778484f8bde3dea404c71d0e36186419086f286bb416c36b83f50a860dd41bd85491fd6145c1978503060e33ea186c32d19e90ade1ae84b91f421bfc1868fa10dae17a47bd8707109e202495d8131210a41947e382b71fb3136c7e54fc78ed61a4c7c24fa182623e841fa871d0a861c6c2a490890c1621d423f902c9f43152429d85e91ef6139c1fa81310e3e1c742a1871b03b23e8430588750b9a3f1c23f90449f8f13644674fa18d2e43fa7c2d0dd0dfe00327bdc0370e3a1c64a328fc50d953dc687694651f8d332e844800d08ce3dc21aec35d006e17a434681310e3e0dfc38e837503b21a5c4b985cd0c1e0a9c199904c86bb1a3434b90f486670a3466c430d8d2644c42f483f5006e1c7c1bf871d0a860dd42a4804d087e1244346812927b202b403785a7055e0c24305830c82530dfc1b6812882630d74199813111ea1a5c4f5413186ba04c41998f23228641ba595c0370a9a14ec23a849b08e526e647a8f230866424a47ac42108323c9a199c33306ba04c40f245df9fce3c8c20a8f1e880f4c947938423212504a6094828086bb0dd41ae806d00de01c401381310e3e0dfc38e837b03b202442038f8b20623f8c19990970bd21734152860b05160cd4853830f15c5101e20f8406866704c4199440786ba0dd4036854300de01c4098803706fe152415284070bbe182c304830d8a2e06641ba837b066a0c347ec8ff31ef60a2c24a8cdc861b0c347c08f8511ea3e82186c30d205241248208503060e0a446da430d861a418c87888f58a06509a2efc37506fe0a947c89039051606647f5903906ea0dec47a905a880f0d74013871f0e3a07642e685e9082641da1aec037009a103c056812d026207f60fe84250826424a0fed06f083241ca098c40f0bbe0d7401b804d00e64f6c1ee837f0a9a076409880a9024602f401881fd2832101a0fec03706fe0db40fe82030bda0a02098c1310ba602cc83b45df826202cc21b90768b5b1c1437e905122b64212243c6fd21d90d760988f1e80f70a9c03d4131885604c2116c3dd006e0dfc2a6836d03b202a405e8281006250640fe41318166103c2168f2b00e6508c01b80b3085a3cac2078073009a4f6c1ee81d910d6080c81c8063084a42ba031c1d3059e0f541bf854d024604a47c88f61017a018c01889b902623efc26d835c816707642f490f280f7) (ReplayFast.packedGroup 6 0x524a190c34528e104e625c813885d70f74a9142958af615dc4a2422d8a4a233a094c22d0b36165c094422da46241cc838819084170eac1e441918b2a1664946418b893e0f74221892b0946029c462413987ba029c2214131839622f2094d08b211e164c946411f87ba10cc2109222823712b442e41098092112a065c5dd2a6d02ce02f8039109902a62638fc928a102763639456810717740414089808e0fc2041c2672625018e27d8ffa808341ac38790d4806f1c3c82f4007a13e13e48784001800e00dc059800101061b840314037806e001c059800100c604c402085d1011240b402e818b10d20a1c10590808113018c01b81310002001c05980410e024aec42a87791fad010683b90390076176c23084d5263100de00380b3000204c4020907b218600ec2ea8037207a01662fd900e806f01040ec871d0e3e001c1ee808921b2184c2e685ef21ba000483d803b026200dc3b08f9500b21c92044c041000e02cc04440418082001c05983dd0002018c24f8b2b026200dc38e81d9093617b4270949b10d6184c04e84631ec23da47a885d5083502760ec80070bda02cc04e848720ed01060008083000e02cc031849f0896018c24f8b2b026200dc68340078002020c031849f16560274098803720de001c22280412136126c7ad84631a0d010604e906f000e018c24f8001010611145958131006e1184683400780020274837803b00c604c4003909b0bb6118498c87ff10be010412e934d0152427a020c09d20de018c003909b08c2000401d81310bb64c643fd81170bd20f5401b871f0e3a07648718963003e1734305860f052a429c81890a30d560bac82a400180c6127c595809d02621c7c1bf871d06da076400085e9016641bc7918491000e426c14084610152427c0c8811b008102a634590aa800f027405986912155000604e8001000e3c8a020c4891f15001e04e80370262018c83790970082426c0038f5b08c2127c59581271575001e2ea81390d4a001c84f87611f15010604e906f00c6127c5958131006e126c2708f5b04ba010423192f30ffe4aec3c1885501963e2c003876127c2427a003d1030e410006000800707ba018c24f8b2b0e3a076442787090e06437487b84e10c2e526a003c00107ba018c24f8b2b026200dc38f837f0e3a0dd40ec90c320ee3cac24d85ed1ec221ac2e684632072184c86382a7051a372c0538ae880030f7403181310e3e1c740ec80a90212000483b90c70c2617342f790cd0bb220043c7818d032606647f58fbf20b60b649d4400180020664387905080030764000886b0bde018c230849f165604c401b853b0a92139c38490ed0ec23e743528f6d024e064c7ec8b348003018c31e83dd093e04c438f871d03b21a7430985cd0bde36bc2fd86130ba21c7c38d862110aa4aeca0480012266001a084c0a907ba1c7c38e81d91e563ccc30985cd0bde1142054c63d0113198c031849f0d39018e04e84ef00c618f4044811f0212425c0548f2a821302cc791843f09221a340948109213d047e04484ef013a047c1169096852b17cc304860b0c1e427c85390310c621a9c0e9875e845b027489f4123a0aa0dd41bd860b0c1e429c1869030823f02cc0448123218e41dc01d84ef00c6176c098803706fe0dd409c8f611ae625d403f82ab023e4d4a091c08901663f7c2774089811213bc091809d045a02a41fd8f32824702242778123013a08b6433909e8247022427780630ba2048c8ad822d0e1243b2116c71f0e36184c3418287064204c47eb818b80ba001a091c3dd09de1c7c38e81d9024617cc2e685ef0c05048e03185d10262188442c938d02620232084c04d0cc604c401b837f06ea169c6bd90311f160abc14a8ae6815300dc1c0408989de018c31e803701520224026807308764f6c0918129045a102c100408989de02a42fa80630ba204c40ec80891e3e18844298117021240b443585ef031504261468108864300dc2a185490c3613c403f840d06422592044c4ef00c604c42e88139015200dc9f0885510a6216495d8117271a15f40448f0700761ef42d28f490b560a1c14689751ea116ae031863d006e07640848f5110d640342f78ccb0dfe3db22bec13127c2215495d84ef0bea018c01b853b0e3215243b593551e1a51942738d26811304c49f08855257600dc04487f909b23c34a328f36811304c49f08859271a13bc0548663006e1c6401d80891589083668486630cd24e6c1538cd881130dfc1ba811f0eae0224155805912ea3e02054c063013a04c483793e110aa216495d938d01523c8c3b584d302621ef47f1820d21464fbc3e440a9813a41bc098803701521fe4a328fb6815341bc85193ef03263eda031c09d00c6426c34a90aa80c704c401b871f0e3a07641ee80b3015241dc861849b0bda3d8443585cd008240e42f98613218e0a344378f2b009a01cc21d93db00c6080a054c3dd0e3e1c740ec80a90c2617342f6868f21d10e0621d812d27b502a62be8381026200dc05490d909c212b42598ab8815304c401b93e110aa216495d938d0b5616b401d80411e5e02a47b245ad8b5604c401b85ad040217bc9ce90dc8b5b04c4026808d1e5d16ae0988037295a138401985aa8afb02740ec907b0bda121e2d68fee87030f74098871f0a9a0e042a1853b03b2187c89a93e10bda21ac98f857d21e2))) (q (ReplayFast.packedGroup 6 0x7e0e687050386007c2ac878f2956248a00fc1c90386007c24f81cd0e0a224c2bd88df111a22848c48867118901ae2dc85c90b59007e0e481cd0e0a007c0e1905d07be4c2ca55829480cb18ac0558444803f0734382818b08ea062c2e085b9038e18b4100801f245a0f7492281c7031601942e085c900d608fc1a391210dee1bcc20b8a2f13c20032035c201003e48b41189107008e178c1ee9245038e062c03582372242105c02f938f117a046c8b0406b8402007c9168231220e178c032925507ba49148f5806b05d60a3418e87bf25ce50f48b0938b23020aa43e642eb848208c60328201003e49541ee92450bfe48b40e38231092247ac890828d082e00ec437401f838e062c34881c30126007c01680f30b2a458a100c63d0316019434f87551099062e0e481c705d61d540e1801f031616e43158201220e007c01680f322c6099445042eb838e18ac4c0411b823a007c016811b025d071e03285c70b721a8434e87550cc1062e0e6818b0e09046e0e380f28207000480384d92041037e1bf88b080cb019408f870480cb198c032811b05d6126c08188c501be22da081c2eb02360194331810289370bac08d80650cc607240e0878f0e410bae03282eb08eb11d451984a7143511d625184a5142d0bae09c8065118a128c464411b85d6009c08d802711c90bae0138131812628ba08dc2eb1309040e0e481c3020503be133913c81bf155ca5840658236116c01385c70b820f741ef813101de15bc06f944108ea1a1c918924924a6226c2fc85d511d6441c24d943f00764494117868323da0a1c03240df8262037c34786892946237a390c77b07560edc49c413191e204c4347872091e3009c08d8663124629d42ac877b076e2562475c5d5008e50fa08dc3df093e04c408d847316fe510423b88df283e23ac292891291df03dc80e48eb817e154c013866311d5046e3428687093e04c41ee9533023628a2475c95914ea52bc43f89ab0f3a543a46cc11d007d233e05f812e9163000413e489b87ba48c4924841524a521a6a6a94d28bbf177c0f24867a9ba124a42fc38f04d206ba42ec5790af6257a429c00106fe0db413e4725872e3ea2081c78f0ef60edc44940ef87be1a343429440804f009c08187470382528c32a83a31e4215c400f802d01de06e40ab87248cdb0f0c33644ef81ee127c9c24103804e040c38d81a3251a163428f8a688207009c2b58294804f217c08188530e8e1c840138535298226d451992d51281009e3a38721003e00b427792bd0caa03cc01344ef94660dac27740279466009c01f84ef8aee13bc38d928d0b1a250451a83a9037a4b543e380f7136a278c33e94d112ed214e4c088df05d621360498a28852b149452d410389de21a41c485590a3e0a54081883f0fea205c4298a4a852b147c22d84ef10d20e242ac801f005a1d1c14a883f10ce226c46780f3092603243ce8845109a21740ca89c9067e452a433c2950e8e147c22d84ef10d20e242ac885f10ce22c494c885d13424fcc42248b189de21a41c482950e8e03d441f852513cd219e1ce87470caa4af429a94c11162219a14ac74709de21a42ac87f10fea1e7440b9271027e0a52458c74729824a6452289bd25aa253a433c83f0b82009c969896d10ce22c2467c7471136263419f951f1259226e1d087790caa4ccc9ae486990d2147c48c47218e4207fc8c4486990be13bc2c683dd07c2143c0b4926f11d5217e277927b0fde217c28f891910d21d1c49148698b82009c2c69299298223fc969883f070a0e1c47c88f1111a23bc433c0a52749217e93d88430fde1ea43ce84ef0ab20e24938851f107e04fc08187470529217694c8a45146a214e2bb884f89461642081c3dd07c229a44fa858d0302040a426c51f052a29a494c89f4852b13bc1e2858f07ba073c14a85912a6614942d58139143920061c8834f1ef11ef604989fa89df1ef40e484ef0f791ffe32994a28ff719f4a6847c98c5626ea37bc74f077a0fb439f858d0ded1ef645b88df072e43e444d478f8ab2155c48547839bb20f4a3bec00128651de61d086550e511dae1d094348e4b16849ae81590b551c1638288d88e4312cc098c56d02611c160498139144d037e1ef856f0966037c23a470182b223ca370c5b90b921b3436886ab8ad21a963aa8655296919b633e82aa8c3f1d5407a45d987561762301c3a303710bae25c82ea8bb30e148d392588ba30af419d86df062916b627686cd0b570f842b484e885730ae433645a5a52206b22cac907142e03244ca459382d215f636b851289df024c09c89fa82630f7ca63411f8262047c31581cb113513862b2858b0e92167208fc11f0263024c098411f87ba12d422040a98b12143a049c0930a5202a42908a62815313cc08f818d032602a226ac3bb264502a6294852707ba29540548a62890f15940c8c5890b39047e1ee819108a2047c34b953488a3108421b842d2449064608f84510d2e0642228c3dd2a69106e2c6855083230f740c8840d8826107c889440b830e143a0c8d10f025310ac88d409382520f7420581910126166c20990a8881704a41ee81fd0b36104c855419187ba0f7c1f081912a62165c2c9855082530f741ef83e10252127ca9885990b2a07f40498550823f047c1ee83fb221e106488843fb884a104c88c411f885a047a1c0c2c10732) (q (ReplayFast.packedGroup 6 0x17ec2e9903508c2285211ac00700de14ec2a6847300020dfc1b6827d05da08d42fb85fb0ba60ca42308d6d04ce408c4048ffe865342ec404903485db00041bf836d04fa001c80b90af04ce118431f42358ba6176c0008177220e118400087190c4250fc42a804525763eac1f582ed09a61b3a0bbc5db008e099ca8b406f80021c64859901b2186011c2f1842700de05dc98e885525764b9c04481e909a60b3c36741778bee17ec0068809207901be00f90c300021c7c38e85f121ba01bc2f985fb0b9a076c81e406f8002406c2f18047263a215495d92e701121aec0f44007808200041bf836d000e183c11a88090d224e24345869704fa01bc0bb8f85000208fc81086ff204508fe1338cc882ef14ec2a68473047e41cc83d8329271605dc2328f56865323d4191d39b20dd08fe00f871d0e3e076c2e685cf1012109485990b921761a9c85b8001220e07441ea86310bfa1d7c3d9952e82ef00049c5817704ce083e1348f4c82ef1c646c0406f800e08d4020868b0d2e4e6c1bf837505561c6c0fe8c251a2633641f08d08800f0104003868b0d2e18340378691271250b4031c37f06ea0a9c000836d04fa018c0bb820f085a1094793420f9992083c13383332079083e2a4853b09ce00047ff8103051a373a0bbc00106fe0db413e8f33216e05dc2198cc880df00041bf836d06ea08fc34882a704fa083c79990b702ee10cc4c8806e841f083c0009107206a0c8c859420f8002083c78b8f131e5e0c8e1468267130e01ba107c0010866083c81e901b051a180402e944b2799083e0378001132226bc133828d1ffd01be31490f280c70004816907b1e3e401c84082672a4d001e020868b0082018c037808b047e0dfc1ba82a7003e15242a1850d0e3e1c7438d86970c4a18a447a85cd143e28ac50c89af0cd2001a045c5490a861434000837f06da0dd434586910d2e0a9c13e808b206a41248208419090a13e475f408b811605dc1468cd919ba0fdc67041778002407c13390d88117333466483f719a101be000837f06da0dd4805903100de1a2c34882a7213e09f484d828d04ce330a037c001201608fc791803900ba1a4484d85dd04ce4c4c3d98117063a1a2c84f40638a861524104935b00c50106020806f0b2a42aa031c71d0e36182c378404180c64354020871b011613cc0bb904d046a37fc4fb8d1282ef007c03190d501161c7c38e871b02ee43d43048f7b0c52173451584f30e3a1c6c37889f682ef05dc331820706fe0dd40dac2a7066505de00f8663040e018c86a871f06fe1c741ba82a7051a26bc7cb408b80c6435403790ab00821c646888001204e08d411f904d1e7e4d0401c880f0efe1d5a031c17700de42ac20f80410e362024826808b0dea0bfc19180631e75022e03790ab083e17e4279808b268105de38190fe81170004813880d10b206d2042c12b01e101be03790ff0a860dd41bd8549211e02147fd851109fa13fc8268335061e397c215842d21aa0a3c79f408580de43fc381946121a901be020871d0e36185c9618ffb00de435440482090de241342798067010a0bfc0208001204e423c2f193c3032a3f4a042d1d900e63cfc216908e80df185c03791d71e7d01be9618ffb00820004813803900b610dc0458777022e20240d8904d05fe083a020c06f20d6010410485aa80df01bc79f817721aa02140ed8329215621ac000902720d600e438590fb211e10bc2f590e909fe06047fd805b019505de04281db065242ac435906b0002409c0378f3f0072179c87d908f001e1ee440181768653007c04281db00de41ac00090270e3e0dfc38e836d06f60ca486a860f0b9a179c2f2945f21f627ac874827d05ae099c6a3432987ea021438e854306ea1c6c1bd8549065221d41974329810a0ca428e408585fe0004813806f1e7e0dd41bd904d065a0cac96190ab260e1f149c68fd480df41ac1bf854306ea0dec2a4808500da01c4039806f1f4a0a9482690ab1ff60cac1458303093643fc28b85031b690216042904d27361c742a1871b0a9213ec43a850c89f742ac2ca84fb20d61bec2d5c70721fd13ee855906b0002409c1b6854306f615247fd850f09f6064c7e982f305aa3882042d06b031a3fec2d590ab0b2a02122d5c37506f6081c19581b11ff6081c000906b0a86152487f851109fa21e412194268b2b104c847449b80021c7438d8cd71f1e3dca186c37506f61b5c18643df898e139a1eec01f077e094416091ad1a76069c1be907900624ef486b422d86ee0da417940db803e034406d4131803e17b4998411f803e015c01f4093a14230fa035c1572925009e1ab83c8803f047c3828027023e1c141ef83dd10ba04c400f822d012624f42928347143a1e6c38a849b28f601ac09f92708937007c0af80930b5628a21f0cf1524f24b520f1c34503c508b6116811f093508b608f8705003e14a45114139866e431200fc11f003e0f8409c81cf297e047c11687048263239409c81308b271fdc23ac389107d0f7e23a813907bd126e28f870488eb007c3de43df803e22da1a3d27b24ee49bc2c994968683162c39e42eb8712082a14ac3c10e85062e1dc818a84030ef4392402d87764aaa00fc1c911be007c01681c30caa52ac3aa87790dc20e4c0e4834f24ae0802118c0dd04f50806a1283d2838f1d2c962418b8682514a08dc3d10495) (ReplayFast.packedGroup 6 0x5c076435d82e20cec36f83af25090cce4ce81ba865b0b04a4e4329845e3df2191c2c1068a0bda15bc2b70f350c7612c8646861b15c40a681b8860f49f496a43058bce1f72180c26d0e810bc637486e300b90bb693982ea8263094496682a5253e04c413d42db8712169417542d982d249ec93742d78b1a1cf215fc39d0e550ade93d92d48537162c2b2874104da1d0a14cd51125a90a3e0508097006109b630892bd0c6601ea11fc6330c26017209ac13506020afc3ca8174846b18d405c8458803f007ca264233803e3c02111c01f1331083e00f934e841b007c4234209803e3d0a0fec01f131107ae00f88a683d3007c51841e5803e21020dbc01f04d9015e00f8056836b007c99841b1803e06da0cec01f2935065e00f878882ef007c9674123803e539a08bc01f29dd044e00f8642820b007ca724103803e524205ac01f27ad02ce00f9350811f007c99d408b803e4c12044c01f0e5901ee00f92fc80bb007c2e64031803e00c2020c3910f0500de0278104801f50441978222800f00dc007800700821c742a1871b0a9221d43e94041a73600de007807b006e10dc2158f1e806f003c003807b00821c3c00090031e3640a482885fb00ba08cc0bb90630d0e00da043c339213901ee003800f031a0dd41bd832b0fa601be2a1871b0a9206c43c3405f89d21b3a007c00f00de017a031c01f27ea3e5a02fc041000e01ec31487190e3a021c84a807b0bca1a2c34b805f2736018a02fc00106fe0db413e871d0a861c6c2a48db100c621d402f9055201641bc08990a280bf00047c2823f1e264084803805f105501ee00f871f0e3a01ea043c01f0e3e1c741b6837b28be01ee03d90f30b9a183c305869713721894045812280f7170ca80406f801e001c000871d06da150c1ba871906f615240c6819305e601bc024812727ca0cac1048511051e021c84a807a810f15242a1851100020dec1b682f3010e02247ed902920ce214482a408986ea0dec19580890e0e3fe2044c0892092429c30393ec81130c1c27e8e06810f06747d7406f80020dec003836d05e601041bf853b0a9209ec348803b00de13a404385e700f6351c6a683e3210a13747d9407b800201ea043c5490a7613a438c800106f60db4179871d0da61a5c043807b80f6400c81082d91f55021e6a3898b21e607f203dd32105ae0b6c7d7406f8a7615341bf836d000209ec02087190076360434b847880b3183c11b8f7c801f001c020800106da0dec007805924ca090c038806f00f60bcc00f8001202e0dfc1b6837b0a920634052809f1fd604f401880871ec209ec1328aca810f02bc7df8001202e074405a8f9100c250bc83b407b8326003a037c00f0002405c03d905a80b3003c000901720b641dc02c806f00f633a2037c06f001d016602c8413212d01660078001202e416c037805900f70b5467d406f80020db41bd8f7680b31c741ba871b06f64e6c037903920b60dd41bd90d1065a07aa007c001202e416c1b6837b1e56092c01c807b05ea433416b800f19d21ecc08b80592736177a02ccf2b20b640e402e808f063a434486380870d1e016203dc00104963cac82d808900f642bc219939b2072021c18690d08113000480b8f2b0496416c84b81e500be25c4044907705363efc05990d1030e0d72059c01f0002405c01c871f0e3a18642e685eb0196430a044d05b06fe0dd481c830d21a211fc30881b5218d01ee1ba837b00f64e6c043832c80f70004125905b09e2021c81c90d1060a0004125837f06ea081c347807b218d021e38e83750e360dec037d2c30c2e0cac3794007800e01041e8859b26cd016620390af1e56107484b403b800200ec107901a8077099c1328f64800f001c000803b202e42bc83b85e300b209740378f2b08522264059805d212e4e6c81c406f8002097480b85e3008e4c4c3dc8803032e3efc212829880b3001c01d9077215e1094003803b20ee000480b85e3008e01bc38f871d0a761c642a480590cc2116c2f088050ede07a416786cd219a139c26c87191d8901660038001202e178c023853b0e3215242f594f7219a4e74402876f297607a201dc06f0082000438f87190076441c83980470bc61a1c85b85f500b2174c9f088eb10aa116c95d92e70cc202240f485eb09a652ec85c40598002441c839804704ba20d497388550ba64f8201dc199008201bc11a8427007601643438f3280b3000478980470baa1c7c38c85f527c223ac42a845b25764b9c044808703d2097433085eb0d763cda01dc041000e01bc11a805903b6109c2ea80010a9a150c29d854900760834343901f27c20bc442a9395257621ac33585eb02050836020800700b243bc213868708124e6c84f4059884e00041bf83750e36091402c8fff1e2e344c8778687206208348204059884e1754000837f06ea1a1c1538cd9051a407c799804700b108d600090070bae066478f8435007201648778323205901be003800106fe0db438c827d00de401c83d82671aea174c83b406f8a7615342398007000201bc11a85f105da0ca415b801f0652000438f871d08c2109c0bb8a150d3a40842e686110dfa408a194c01f00020dfc1b6827d0e3e1c7480b90af04ce11846b6899708221a7480985cc85db007c29d854d08e600041bf836d04fa1c7c38e85f30b9a0bb480b90af04ce11844cb42ed83b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc07785028ba7076c24d8a7084630e7c11845cd879e258224dc49b2a3d172e0ed81dd054e0a9433188ee8917122c4e745c98abe541a2e3c339057a4c9a26ec1db03ba13722e1c3a11f8117061d08655291516ee3a38655294516e60ca84e88b5b15740a3833f05b516ae2c587428b4b0cf44b545a38d120aa22a6c3890abe06b22a4c4ff14d513761e184dc8a8752cc2ce4503867e0cf44e3404f8686013a077c1df03b203ba27dc58b2985126e3f7927b24ee14ea242c15f205d109e3fb883e879f109c0e08485079e16ec2e5849b06a21b3224dc3cf0696140c24d8427079e15241a884fb066e06640e5854d0a8625422a6c59514be15344f74595871214722a6c5d10a3e27522a4c8e711f624541a885d111ed140e2428503079d14ee4e79033295d140e2dd85cb06a2065436884d98ad253aa24dc427079e00fc0ed81d90332072c1228a070c5614a44fc4427879e0d4424283cf084e22a42dd85cb069622b4368888f0ba21c544684427807e22cc24283cf066e16ec0ed801d0b96076401580eb11120d2c0cc88ad0d9a091431588b9084e0e943a9837909362302242c4d9079e0cdc0ed81d906960d440ca8199090a091227cc56d2a39121627d84f90a0612142d083a30ae21a443974485890a00fc0e7853b13aa13b429289d08a7713ec29d88fb07921fc43ce90a109da279229dc2bd0a76239c4a8934b128e15a427584c70a87147c4a5453b857a174429d891b122a14944878569250114ee9a584ed14a214762bd85590792541c3f787f5017e49ec40b81bd0b2203dc24f812e8a0707140e588a9115a223c44482bd0ba24d2c4689521119513e627c84ff8396236a27cc4f90382236a27dc3a9074a24c227cc48513520f243f8879d14d6247c4ec851f091a42845328a3f1ece295a26ec67d054d13661e7803f11660cdc1a58351032a07044ef89cb12020af49a584ed13fd12161c283871315108ea6c8478879f077c93293f5080e06340558423079e11c445143cf91720f3c213c52911a90f3e456833d074a22740c681d9038a223c2428889079e05c4468849b118212c4213449b891a2272213c5890b86172c2b183f30d221d3423c86f329b1108e203803f116510262b88602879f46ac1329136814741a4175403f81460d3c21193f50146076401f836503be3dda12fd1c704ce485a051c25f1252028c447425f807e0ef412f89830146238212fc03f0392161c0d083b9077a170c2e581d90de60f2c45488ad04be2272051c0a501450a46148828d22ed097e36e838b06764d8412f91c8879b093c1c59360872b12b4239403f807e072438c88da81df0bcc0af8f98807f07740ef803f072e102201fc9a9079a03bc0ee802503be0e0c0d18485007d03be1e78395079a109c24281d904d203ba23fc26908fd121600e802b024e03aa23fc26722750f361e681dd03be10261c181c90811109e0018427254110d68e282652291109e1e68423014a236a1e6c1db03b20f34211c1c9112d0f361e682408147076c0ec80a288130074012802b034603ac01f4035872600740ee81d9005600d4a454407814a4fd21fdc3a90756256a1f5c7f72a3d0de62b283f30962194c417436da5c2144a17ac57b0b0e161477642e786ca0caa172c64105ca1d0c29a8541257a0da431d42e586ca0dc495e85390c750ace0f2879084ef1ba416b41fd86724caa0fbc09f03de09020d8c67d0e89015e3639420809f084c974403b96b21b74589403783920a1c1e2825d009e0df401b83bb1a7609441c8837920f206dc1e9803b05ee0bcc0f6868b00ae3ee40d881d907ba4db40fe82771ef207dc68086df1a5d09de2a2854b0a1907de9b681f70dba30820fec0031e72433c85284230bf2219442b82b283ef198c2a2854b1e0a05a428b8ac113662ad2027c037077634ec1288391254221840fb804f24ea07e40288197036d013e1dd839107a600ec0fb827705f2094443085eb036a1a1c0278d0c836b0aac0da82a483ef00dc8d683bb04a20e4443092a128524a3c13d85ed05ca0bd417381f70bda0eec2d1802d0c6618240fe42f5847e13c401642e787760e44128827b251e07dc01b928705ca08cc8d68f3102160bd40e6818d015a4a8407b82e7285217b443083d31ef2065c66d8695033a00b430c851324a20db41f583fb1546128c55043fb9f26147c5aa43eb961a128c585436d95522d64589906d0ce10bd601b83bb0722094413d81f7251e46b41728f31250e08cc08582e7285200ec1e982f509e21a54224875902a613b49d88b2c85eb0eec1c8942907a61a1c01642e587220eeca1483d30d0e013e9b18077005900ee128803707220eec01d8b7906fa0e0a01dc3bb04a20e4401b804f1a7606dc1e9868f007506c603c807f054900ee128803b24ea0e441dd803705ca0e0c29e81b10a9e11ca0d8c3bb04a200ec93a8391006e0b941c181a70366072492b415388a20fec06fc40d221d00ee1dd803704a20e440278d3b036e1a1c1e9403787220dec38c871d00020bd401b80df0bd61b2c1c8837b00020bcc1dd837f006e09ec83c83d302a60db201bc1c907220dec00082f305ea0dfc2a6871d0a760eec1e9803b036600dc07882ab054a06c4347847280770e441bd800105e60bd4003871d0e32057c365945f0bd6271401d8cd486db00041bf80df04f61a1c0db40ed8042) (ReplayFast.packedGroup 6 0x110c0ae8151080200c406d845526150d663d9857707b60f642c888431096206c3fb83d70cc6149428f8911122e203449385f70b1a23f41f6890306b220fa406c5770b22210c3d983db07b21c4c41481a111d11ece40685250f650c361d18409061a0554018483582fe03940c384088c63025c0728630905f17ac36840e581aa0394018482b8e7609b2410c5e70bca180a40ec52514b1203e4428817109d203638a81c10a3e234a404c51f14cd200e28f894c8fe7147c2928a4e8c8f12b432347e78a4a28023e9c52512911f3629288cc8f7f072446b47bd8b06291a3dcc4ab066e0cf419f89f11fa2275a3d9c1c111991e463a394a30b421904045878f8cf209da3c4c74725311e1e19e833f13d202744e947838dda06c224bc1c111ad0f5e1eb83d90aee125a3bfc33f13ad0d661ad835910510c062b483008e0b19f495c44ab89561c123afd283092d1bf6a578489139d12ae25586fd039622ea37ec6fd0a4e148425881cb119a234c0c8875311b91d162c493988dfb1d1437e475782ee13a23a2c7450b161d34a6084ab039622ec3bf8891118e229425087568e8b1d7c0e281cb0e26222c0cf88910b0e1d1446e477f874e0ea4497477d8b6a11623bbc58710511d969f481748eaf04043b247178fde4aba0efc37306d6077a37ec1cb118512ae0e584aa8df71d4c2ce44ab895622422d5c2c1068a1c5a25bc7e710fe5202255c6fd07ae0f643ab84e10e92127c25584b71186231c2c286fb114a0f0c2d581df0cc60e8c1d084971116227c9f9881c8ecb0f5c1ec858525b206f23abc7570ebf072c4714759a4da022a3abc6fd0ea61d5c3ac84ab096e230a3acc1cb0dfa15942ce85410eae161c38981a107b60f644618f210ca60e8c1ce8b7f111622ac46690a10aba50023abc6fd0b0e1c4c0d0874587b60f640e59483113e1d142af940109251d160e281cb11151cb693d87af0fde2214a8f8707292d1c9637685128e43029c0cd470b88aa05da382c1cd039622d237ec1cb11b91bee2c2810107ae0f6424f849910421ec496a46f783e218a412546e18d820172369cb3b09462d12365d0530d8e22ba359c25106ce0b1c13e929f00a200c2353c3bf04260a9c24d8377066e3c22245d27b24ee122a335c3d907b61f9a330c3bf23b506ae7de81aa8c8f159c0ac94bf03b24efc26584c90226035414785fd8c46112a2efc5910af215ec2e5c525196d1706334877a8b4b195c959454980a64322098c3c32555007600e813089ff00742fe4301803a0c02203c01d080d137600e84fe87bb00742a442b3803a0aca147c01d051d08fe00e823e85e30074178426d803a09b20efc01d03bd0f3e00e83dc81b7007406d4327803a43ca00fc01d003d08c600e86b2841f0074107420d803a08320f2c01d03c9077600e85de833b00740ce4197803a065a0bbc01d02ed048e00e8122822f007408b4113803a044a082c01d0209040e00e8102811700740454089803a022203dc01d00f5017600e805c8063007401841db864e1caa0ecc3950a8e4b2a01fc56d2395007600e8647079d00764bf801d12de170401f401d912e24a40ed81d903ba260c00e82b112ce126c2e583bf0b49077600e82b109ba259a0ecc1dd03b20e1c1c48961046223b2323c25d0039190e1ce86d08a8b0dcc2a28742885f534c4349253085e4492319d27724f6161c31981ba8b570f0c2d5463fa3c649cc23a4633a91e120a318c1930811188635086330d450136124804d04851846038804d0bde1df2304c06101621d92303c2c7296d180e1d194bc8bff179c2f287268bfb0694081837c8bf70efc38e92cd0e3e0944152808f0ca2214a098c3bf04a20a9410f8719074204c408181a521a504c61d08719077e09441be92eb026117e60a382da8bef16342fb45dd870a17721cac56707290de63a98378881b108420645f783024bea0c8c56103210b963a382e48be70e4c84841b1878606c21efc56107bd02761ce809c8bc315b4a8c446f8bce4dca0f4c37103d108d623782348bbf1c6479a431b877e0c6a2eec3390fe5175e1cd8ff08bab056c67345d38bca4f2a2e6c5e51efd0dfe1a88f2483d30dfc0f445498b1a4bd418e82f089ff16341788740880f1634180c397077a0c021fdc2c90d6d0c063a58301038d0b2e86287ee85370e8c148c7471e4109e60e08b8283bf1d2414d40358742197ca0a402f81c23d0200ec5cd006a0072015c291230e0a2c8f8401d805617340ec802f291609fc1d0839f141602fc48f84ff13820e9c46d80e103be0072077c33f2a0d00be01585cd01de195446d89c10caa07640ee8231123e0e9c01740ef8b9a1954505402b8b9a00ac077893503b607740ec8279059609ea13cc1d907f609e47e08a0a87f724d40ed948b05970d947b784dd141d03be2e680358392070c01a402b8b9a0764077802b0b8613741fd802f805e077e19b840712fd00be1c4854912fe2554052851c805707640ee823103b6077c47688e7123e101c1a8871907420cdc47b948b070a18f424d8003124a0f0c1c14025823a09ea00ec01d004a00bc01595070b92156451b40ef81de0b2c32b948b06ca4052281c19509d90b2e0ec85c303b6077483e827f04f60d9415386850a060b2c4bf4503a4ca225a077c1d9073e140c1c285c312fe27641a880ee8a0707641cf85c309ba255480a83bf0ba6)) (q (ReplayFast.packedGroup 6 0x1ed405f8b530cbe2cdc1768b1f069a00da176c55f076e17241f7948c85cb0dc4781418b8f5221fc24190570dae05a40c542d38e8e1daa136c56701b64efa0e3c0bf2a0d04d63a8883e800b00140e38803000a04d449b854512ba071c1ac82d304da1f4a169c00506b2071c2ac87f5102e250c2bb884f0b2224fc25289571276045c3e9426d88ea17dc499423f8b26212a09ac0050bc1002e052812e800b002c002881d038d002e0058005038e15ec1ac823f06be0d6c1368a670bee27cc09a81bd14924b5446e89c305a6212c3fb847503922832169c00b038e15ec1ac855907aa1644244867d20fd04d600281c70af60d642ac87a924f61e7442181af035a164405f813f093e4f1409a426d800a09b40e3423f800a071c11f826d89e6202211fc00506b2067c0e385590af608fc53384c70cd621149658134847f0d640cf81c70af615641ec83db0a661e94002813f2a1a057c4ed41359482213c524400b800a1514539400585da04d42638569000a002c2c6801329ee098439586bd047e0b5c13b82e4847f09b411f850c84c316341b2836b0e8653d426e40138b1a131c2b487190e4e4af4361836506d61374a798742801704d4002856905da071c2bd800b027e53aa005c3590a8a03d44ee838d038e15640cf83d507b60f640d6879b211a20a2002c74705a60bb409a8261038e15ec2a283590ab214a40028a2d022e164452184a3149900161d4813509a60bb42798359038e1564009800b000a210c422884b24f61e743fb926f035a486441f876502950b4e3a385450eaa2842130c5690a8a0d641c4838d04c21d2c02b89dc84c315a402b89cc826b04d43a384aa826b071c2bd83590ab2067c3ba83d907b614cc3d287f70f620bb427984970efe0b4c1c483a9079249bca469271066e05a405f813f0336029c09a87eb04c21e1c29141358b5e002c09a47878742093432a82808eff072424b42d38fce071a09ac2d30269148e0e3899f0a46264a3bac3d5211912ae2a284ab038d0bb60e387f3038e0d64176877514060e241d487870a5228844698777814e14723bac51f038d0bb60e3851f05d915161ed83d9038e0d64a76887f0eea1ea4a5785790ab221142c889cf091215140e488c68eeb15142f0c1c9112115162a281c70af20d642ac83db07b253b442285910f5221fc49b94af139e12244fe4545838e0d641ed83d929da1fc443f83890756533c38383c88957149452e44978f9a071a1aec56901161c9a176c1c911a5071e25581c714de1ef425584971412071c537835907120eac176833706ba0ccc175902b02d21fbc331927b24ee1ddc4e79497290215742af80f70dae1b745308a5314da28e44f88513148e4b544df84e3a546045c9cd42ed89560bb44be435d8956254a176c4ab038e29bc17689bf12a60f8452342ed89560bb44f884ab12a6084c25584971412071c537835907123c2424d82c10efd0bb625584971412071c5378359067a1b741769496838f12ac1ae8a53038e146c530446d872e1d2c395435d895629b42b484e314120e5c3a5872b01ea1af44eb84ab14da254c3a583970e5652d42f5863d038e29841ac83d507b252ac3528641024628e44d286790abe0324159846d13e220443ef835c89c712ac53681c714c2138c2a289f10dbe1d1c07a89d7057a0c544a94545895629b40e38a61148e15a42908a250956151493d8953095629b43a392d5137e235c0f3867d09721bac37281230d3d15163cd8359095629b43a3876b134a0ac424989bf1472235c4be94c10cfa534408690250ca6036c2598de289c712ac19f833d13ae02744f843dd871205c42c083328677157c06483a92a0d071e2558a6d0e8e071c2c684ab0e820b5c1de83c3141226fc1ee867506750f762558a6d05621de44d2433b89560cec5298359038e16343a083bd14124a644f882d714da1ae40fe89d70cf2041219dc4ab038e16343a0837306ca0b5c536871b098e15a439592bd0aa21b0c35e823f278d0b9638d87430a8a0d940ee8551055f18d495e41c789561bb44f886e30dd229b41ac83d507b20abc529855d038e4d7c33a82f105ca275c1ce8fa7020a20ac4d287290ada0e3c31e8a39019211b49bd881885cb0d642ae838d057a1aec19d81470eea138a141c2bd06764d2a0e3c35909560abc529855d0dda27c42c68a6d038e28241c487b9074a0b9429c856d147211d4a83848d0fe202fc4d2879d214206b44eb813f05060954324863a85070e8437482f1020a196c0fc828285cb12ac2c68a6d038e28243dc82af14a61bb44f886e905ca0bc41d28359095611d43f8879d2142275c00f86590cb60f72172c4ab05ca29b21eec9a5091a28e2180c67505c90abe25586ed13e229b42c6830114120e943dc8569098e1b8c374835912a60abc415935f06d60e84a7a89a501160bc424687270cb228e2157c4ab0b1a1b5c37689f114da0c0450487b906b20e24a8f87ef24f60e942b48a470b0a4b540de89bf01ee0f0c02b949513ae26942ee848d040e28e415783dd06d21782271c35907aa0f6c0a384e2892f12ac3df435989560d6424b891c8eef06841ed83d90e261dda3d9c09f204a025401843d7895e4f121acc7b306b215544888529120a24842ab89090a3e045c48b43598f6624343d98359093e128c252888b12122414053851f122e149448884c72596) (q (ReplayFast.packedGroup 6 0xdc4018f3109e2144c01186b58d6a3e7c1c1490b80321ed401b88e291e719d448443d391e6144a171c85307260b8c1e94909877a1372483d2bd0e5215a4a7142cd84a24d7c16685110a960e0a291c3530491100e10f8523023e0e0a014c251255208540cb8029080523d611088f4913309441c988988a470b2411085228e4b0604392441b8e36106a482c3af0f4d240e2f290bc92030ffc305851291ff14d49d348fd86ee04f405948fb8b1a3d8a47cc60b278d23de2db92a691eb1bbc19848f3899a1bca478c22d251d23be30b917291db15a4324872f0c76022a475c37704aa0cbc373805c87f713341fd422b8456143a3f9c1ed0fe50206200808091d34e6c8c283308c0f14dc29a8229230a143a0c1c1830c0d0fee37383fa81971a2c12440398072032a44cd2b3113209f2325c71d0c96214a473d4610a19239603b806d0491238e128839328fa4aca09dc1a50275238694493650a2517b635086210d0509ee14085ed04f5237e2ab8de091bb0c04178805d0cf20b5a46dc38d17bd235e21b842b222123561fa844291a704043d348d18a4a3a9202bc56900ad23362c694c0919714a459848898b5e222438047c38a6e1f0a3eac3990fa9232630b860b0891231e17882d6918b131c286807d2731230e1d583a518fd23062928c0a917b0cf45e848bb8ada007a45cc52517f922de294852517cd22d62948bec9167149454548b187420a42157c33d2a0d077615781dc915f195c23b48ad953e129455148ab8a522a7a454c5291651229e2948afa914b14a454247838b1a1e0a451c529192522862ac855517b1227e2ac855717c522762948b16913718a434e489980a24d6204bc58f012e073a44bc365284921b6436819a8807100c06b8030812f1c5404b47c186a21f02449c525157d22462bd85771545223e57292d51635025e04b85bb10dd22361d49512901b203455947a78af61e9a445c68f253121562928ca68fcb14946e047d383da49d2074c6750c75025e38a87010e2a1f94074947510824ec404b85af01c61f4c42a88898a4a2cfc1f08aec8fa71f4c407c525161d1f4e2bc852523c6203c59f40e38a4a2cd204bc5710d7e055c071817f1e16100404b819b0fa60d1437948798756210c6c1884a8b83128c2e04875966a128c59f47e58e2a21ba380c525169d038e1cf81572832038a114c537045119ce31d805c8cbb128c9c245af8a4a2a9223dc5251639102e160833481d31c0420591dd0cbe07fc47980e908f64e6c23b86970b5e51943f28ffc88f7197c07490b48817197c47980e90ce611ec2a0840a8c971974325805c8807100c01847018e0221be2928b4c90d715545a64869966219c454f48678d061a6a184c6ef0dce0c22432d0c9088d187624f844a880702cc9d1404b8096102210ec403043a187235bc4cd0d6d21862928ed890af478c728484784a24a3c42b8f6b108d21760c081e290af0d440f680952991021e1c28086903b212c3fb9512837305fc40e40e38372034c0714855873e068c12883bf0eca19542e186030bde1b42428c655253d0c3605e830c909b1494768484781a600c2420c6550c0520ae2928c86903b05ec01848198802110a406c339156920262928ea280d70e7c035480387724ce23f9c22d28de0be21e5c3cb069a51b23f5c1e503cd1c2e109834b25ad0e5610f92a283b342d41ca81d929fa1c2a3f3c5251b19038e07180308fa7182c22347cd82ea1e5e3cb80148c93196c324805c8f7f41a423a47bd9d561b7472a47b9871a06ba3dac0ed26a51e1e1f184688eff02fc6f147758c521ecca7d47698e9e530238bc57b0ed116c638b85b08edb2f3460947698aee32a23b2c71d25d518266098f1517fd001600286088ec700143b64015800a00523aec0050eb916c600285b08e2f00143b446b3800a1d8a335c3e11d2d178632b90b48b5f03a47a045938cc640aa2a2d2771ea9148e0ce86b2895715c435244978af2128c1f7c44f25aa040433493f681130224553435f8fe211d2077c0bf01dd0d660cb82aa826b128c33494b0811302241ac8b530b7602245a99483039e02241ac8b530e960ef487e8ac08113022409a857b06bd04d6044835f01122d4c56c83ef163e0e1c1ac87470ffe528c59b864d0c8204d41588aee826b155c33e82b316822c4409a884e87df070c044c089163e2b641ac82b115de13ec0e7408996a62a3456c835901122d442bd945501122d44a558b371682124c95b884e87b31ae49ea435996aa0d6457783e116810c2e1db8713034249ec93b830b02e50d665aa8b5307b22c0c1f78ad907160d640e18b1f1582125c58883390936081c36e85dc892f084c19f849a87df0f641ac8b03074615c4a4186550b861a945a88603253e01442f78203163e4abc96387ef2a0a2c421ecc3ef15b20d641d1858706b62c7c1c38ac107b60f6458843efa90652841f743db85820d0c78443d9a3de49cc41f43598b0e0edc1ec8b1f06b22c0c560871724f649dc29d873504261b74588435996a62a341ec8b1f073a0d6456c83db166e3c84329875320a60fbe5a8852516910f6e1db848d0926032417683370f3643145884359951a0d6456043d996a60f643aa8a8d16060e341dd917516220e5c99c43d996a60f561cb835a86bf07145a8435b8eaa0d3c8484037869e00da1acc39904a24b1c0f6928f1622) (ReplayFast.packedGroup 6 0x1d8c26244bf8c161a6a25bc58703421c4c25f84d6804f161c1d486dd067a19c4a4b80f71102221c15487e30fee081c01383128917122c3cd40fd8abe0eac2e480c701860bac16d87ef24f649dc7c480fc87971914178413989261e6c1d5813909190e4e09192bc86371c4c26084b685c709441dd83930e3212ac3aa86a50caa1b4c4548779212214f444c82e30036420c18d83ca859b1994333848909860b342344953a5ba4aba3f5c7470fd5254615b8492929f0e349b0494d8abe523207ed057139e120c09980fd0dba1f324a5c59b24111efe36e87be9293040c097494787421cbc8299082928b3ec4841494381ee3e4a4a0d22b085a447a06fc45101bd24fe309893da7360aa2372d2032296118c907422d84e208b2194c74706020ca4159c5b30565025e37281e50246025a159c679056524ee5d282b1171d0d0e1a18bd68fd70c0433e94c10fd614d432685ff0d3522b69bb88ad03c924e618087470fd6193495e47518aee1d442d8493784fa430439748ad8bde179c45649359516124c56b49338e360f0c69d8251073219b4a44810b09fe040c3e7822287db1de43528301020a14d433c83ec84b7128c12d491984ae246217bc37706d20bda498c719235a0f3c29e8f5c925f2b3c2498a82925b128c5d3492b8d421a7432a875a8c133e24304492987560ea465244d589aa20fa493c56929ee004a492cb9108ea355225fc4bf1051248e1c38385159524860f9824a923f040c369491da5ea436c154467b8cf6402248dd27724f6415c29d81691e1d24661df933e922f29dc0648a96912312e433d8890922b042c08680309227084c9c882e8819b0004066490f810e2d92485c747119923fe2c682f1036123ce1d5848c864b0c945f0413b8e320efc12883a10da6007406c80cf021a00c409d818291530e5c84883bb04a21de42e186d30caa23cc841823b115123ce32a8fac91d7007408e86d28ed316343b448e5a5aa38ea471c4a7165d23761da87132635236e1f08b3291a719a4252877a8e9f1d3c94c48cb8aee4adc2d848c38aee15e465748ad84fe22a609586a283f7040c324828104fe095405981fb00b908ae115850c9137301496a8b769123188c3504639820a26da00ac63900292226544849315a921cea278a7c90a72a4c0648ade909f15dc2d841358aae04d21eec3af07b91b2e1ce86ca8b63155c427431f8a8e16c2112c31f044920d6328889a8e171d1c46e4611877e1c2a035c35100d50b560bd8834845f08bc308414985aa0522428c3a911851b4e1d088508d6b0064044464b84a20ba2027c3bf009d17ce03a8d0c86670ea419945b18a7213a21a3c579068d0f3e1cc83ce8b4b0e8432a872e8a470e9c1d583a918b5135693991e288071d1c180839d0652041429b87290c9a048c17889b687d30e245fc43e787ce3a242528e7a87cf129c2518e7c8687124c6b04329873a04143954325892635aa166c3e907ce16c2135c65505821f4c0f6834306e20954135832f0dde0412150c5770af6321212dc3b311a5086e36e831682370e9424640e7973e021c5ce4097873a1b1439440539632128c58d404b88ae096a020c20500a6014420440378092012a014d3e711b63862011d0df035d006604b8393008200a401b912b0386200c07380190045039e1dd825112163cc400b80ed11c500a604b8041077609441c9874f0236169432b80d710a609f480c868b00520d2406684d526a623945638f6f1529033612884028053169412883bb20321a2c34780e701ae06e41c9865704fa214c01b802925da4d4c1508fb90a46080c2db88ff059900a6345868f0cf61694073839304a2195c13e8853006e1d541dd84d5065200a410d84f1070611140668b2e8237025c02087550e9e0eec128940d2a062d6c08d832484374d0c798411b90864ad45554041812e0e4c444811b069e057c7bc821b008207b448643b994fa0f84544421b812e046c444815f04360e4c1a78f791219086e1a783930faa1a442f9411b812e0e4c08d88031112070ca2a86ab0436192c04b88890d560ef487e8ac48437046c04b88890386515435584c7072622b42c683ed1ef219e4479818f0ca25144970821b093e1a8c48185e7200203b210dc89128aa1644421927b15562bcc96a88a88237025c44888890386515435583930e9e22b435a83b90692060408d821b0b22127c3698657205e40140c9908329b6112c31388ea8da7025c448888903865154355821b064b1b4c2c8421b908649ec5558af325aa2d1208dc09707261ad40c083490772222435581c30e9e515445684c7122202ac315821904361bdc08d811f11d600043b283250d9a21ca35ac09711121aac0e1874f28aa22b4325c64b093e243448880ab0c564a24224464b91221644421927b0d6a2aac579864b062e0f8436e8b0c915b232c45493b70cd20f841da88ad121d2446055862b0a45243e3bd8aad0f4e2bd45568101168d192e1d8864a8d071a0c95246b58d6a2bd22f9c7b703da34fc0c982f3058217ca444c889012e0e4c7bc8353112524365588abd158e0f8454a485ba8320a3a18fc97510b60c7c28946b5968e4b54556464b876a2b8a30ac6e725ad17ce038818d11c100662f980790032343447145f38be6063c1c98803006e0eec128851300de4bb435a40238be60eec128839326c6135430a94690c96)))) (q (q (ReplayFast.packedGroup 6 0x6e416f83c709ba145e2f386a3093e0a6216fc1e103e20b7c17887d70a2e206c1fa849c865309fc14081f106e21372183c30711310a4e16781d725b6013c0e083290525130e3ec84c306c50a4e16792db0a320e1463d8c5705261fbc44c415b859e4b6c1c28c7b18ae32cc14987d702b514663a38cbe898709342e343298e8e218c1c283a10caa06840f385c9113202fc3f787f104fe0a043ce87d903c2093485083290e260c2c10480fd1b6d0ca673c8ef5258215a435c85a483cf06841c28bcf175a305c15e86dd0b0e525c9b088810512130a0ebc04f03ce075c3b585690a3232cc19492990ab7146c65c45198ed614d42b482cf0ef214dc32a83a1120e156c28c92af0b26135c3f74593859e17646f9848b0f0d146628c8d328ab71dac2b482cf0ef2171432a88ac8a330b3c2e280a506961bdc36886ad26ee3bd434185271d99075e02781e70e8e075c194cc2d03ce32fc052834b067e157c1948181033604fc16d43298bb232e20ebc55f033e0bfc1c283a10caa0ea419487130b0e0cfc2e4889905b60ccc05f80c3018e1fbc0a0828124f609344e7817300c2075c35987950bb205d2194c747070a37ec19f8f3d1131079e0e08b7303820cfc5d682cf074219540da876b0ef2241c2b485c503ce2e043b58569181219541a5868317d60f8c90141e78ed615a4604929903c7146c60741b583821d1c60b814587c2300208dc36f06ee0b140da404f809e0ca40a2811b1ab2353c0e0873318860cf40f18d9b0b0e164c01341e392161d1c6ca80f50fd9046e194804f028a079c0f1811a87d73d7ca4b411b98f60cf408d8c7a83c7079c06481e305da032419d84930f3649dc1d4848d0906309c7d180a500ae39bc29389791cc10cee1768e0883c7079c0f1833d0675078e249879b24f60ea473c874703c633f20f3c96b12ee079c1c381c119be4b92172c48307d6221a0f3c2e5073a070460b890b0e8e19f40f381bf181e30043058619089e1a84154849f097203dc5f5878116e50b960e08bbe828b0b3c96d81451ab207045cb82e51b36310c14fc385265a009c14f849a85cb242c62185d11b29051616792db028a23cc0a282cf25b60cec65f80c90abe0b3c96d8c7b19560af422784930e8e530429a81e70dae0f0c33e879b0f421f7c40a9383040e0a9c1b481bf257a182c31e86a1093e11aa0f1d4c10ae606f407b867b0cda0da40dfc30103ce530429a807a828b05140e08bcf12a62dca0a2c96b059e4b6c02881c1170101460e08bcf182e0af448587470602079c60794c1037e14d407b866d0cf60da403d404f8652156c0288145009e353c62183db19a5013e3f59357009e123209cc1e31f36527436b82210e72198c15594e904b2053c0828322809f0cdc1df87eb027231ac616839d058202941099025009e53ec238837f06420904312817d00621bc408f82570ec90516389855b0abe070499787330fd64d5c14385191346310c2c385d9255e0cfc19987ef05ca0b6c2e4927b24ee113c0a28141028e030c4e784831052018436c80148a33156c19f87eb26ae1232028c55b0fd60144724809d1dea34cc1df883b04263b3419085191df501466cd80c9059e0cfc69980a510760d2c10994fb1d9a0904314820500a2451421691008ab7070499787eb26ae25845b9858712ca2efc04e8c090ab625c4607831b089e30024b8c345058206042388b8085970b2c1e4496592c207045b98733067e126c1098b8092c31fac4b8432992ca25846fd8d4112f636dc6fd83ab067a0ca24bdc9371b5202746f68ce3014a149c6e98979897243aa49bc3ab126e35024bbc1c1179d25c60e08c1692c325941588d9b12c20f846c4496b83822dca4b2c74712d625946a089711b5225ce07a840312cd25c60e08bad1b6e315c06484930f3649ec3e38df30e1619246f6496592d60ac46ac81c1172e310c3a389711a9e03d4201896492e317446ca870b1b1e42843cd927b21c91c2e18087470e1525be3a3839d06024af43948535020a12fe25f873c8e17249c38584dd05e21af4980496d8b1a0c043a3873d04ee1b8c17881230e52179c34d496b86021d1c94c82b30f1e259415889679be6146c6f649659b2a1fb628d8d8e8f1f0c043a3835d011619343f6812288071d1c3c7840292c30ac46214937867e0ca60e0848d1759025e180874706524ddc3758096923738b48508ed48d034b5476945458562377a29ec1c117b90d7e2a2891a85cb161c1c4855f07560baca83833305b61fbc063813324f600140de4209871207540eb89ed06c60d7a0fcc37705c906de1d0825104fa4a7c1e1871b1a7607e40db86810cfe082429e801e91b30e348e786bb210d1e7e28d8ea683ef084c812864b0696043408581f7006119260ad879f239d171e1d0893682b7051c2e3414f829e056c01845c78d76171a13dc2bb062908364788d20803b09441e183a1003a047408688d9253e09ec3b28649041a08840984927898e249a4afc34b21c1257619f9380905b0a14416945091e307b41a888f092b70cf4246495998ae37b46d4833f21424a444384957829e00c24aacd6701922f72454c33d07b92266a8f83c9074e315a3f6c1e5281d1f860ea81d702e51e1e77790a11c891d8e3f686668d4b113c33246678ab6113c25087868ccb156c18d44c590fe1f8439c828d0625130e3f193828983) (q (ReplayFast.packedGroup 6 0xa5c25982e71d5e161c1e68dc5129e341436e84b30ca60b9c14f826300190a7e2c383af0dba1cd444287af265a273c1b280f71fca19ec8b9429784d606ac645805125b60a5c3c081c117ba3a3c72b82bd053e18f416e87330dba161c1d784930f3649ec93b87df206d0b763a383010cfa0d74312869a853f0a7c39986dd1d1e0ebc0e08bdd1d32113c2c380c90abe124c3cd87a124f649dc40a89cf0e721224235429f8e161744753429780a207040d5826b19164cbc96d8dc51cae0af41d785d11d4e1c2c39985870dba237426241ab80a20704135829709660b9c170861525b606ac6168cfd053e34ca0d5c4b30ca60b9c44a81c1265e0e2c0d5871305d631ec15e86dd1956160c9b0873504c621fc00687d905ba1bd4391813f098e0f62175c2eb0fde49dc93d8587014614ec19986d71f46085c10a8169022e0db20d5c0a509660b9c44a8e79197e22a477d8871098e1fbc17a83c724f606f407b867b025e02fc0d5813f27aa1af4045819706390b86028826b052e12cc17082e78ca61d1c180829106ba0d9433c873f0c161a62170c2b105c209ac6db895318ad0b8640d8dfa852f1e1c0278ca112a61744399870b1db509ae14b85c71b8a09ac32982051a0909ae17385c719160a5c6e282e11d1e09ac6824771aa161d5a334c10b29d109ae2c3826b0925171e173829705c201441c5833f0b8e194c3348c2d09660cfc1c5858705d6028c199902b0fde1b5c0b4866324f605444e7859301ee0e5467146698966194c3419357069608146f38c570b060bac19987ef02d218cc0a882190b25171e173833f052e07043b8804f0b8e346a173c29700a21a0c6fd87330ca634cc102c4b3014a0d2c109902529f609042c98629002e081214bc0510d06206c7e6824f0562322c682834b1d32040433492d51fd21eb436b86db0f963a9c7ac8296858f0d9c1734151858e0544a424517a4f628ea170c05103822f743418c1707562dcc40f81c105622f72028c1c900a10aee15e88d880a3070415d92db00a2385c7048bbf1c7e0b846d485171c921b740518c6a8a2f1d1c466851b1c890b861588e1680a30e2c15d92db0382014428b8ea11d5e322c5ee8e570d76051c15e86dd05c23f843eb451780a20aec0e086150a2e1bc637892af12a61fc49498e6e8de339e41418ef48c2b2f3c5b98953182d01463a3861500a23a846e288cd0f3d014630a82bb038201443a386f118ae32cc466855a8de31fb448586f11b6d1fb63f68653096611dc05f88631cde174477748638c92146c73a47ed809e1e3a028c73125b62dcc5d68051170118560e082bb25b60ac47508bdd1cae0af446c80bf12aa3a3c32985f9896611da28bcc7b050632ca15dc2bb1c2e38fc1c38c6b0a2e392415b8da90a36391467883bf014a0d2c10994fb0d4e185431481968a2f1fac1588da88577145c0e087ed05763a846e28eaf19162f742c390a11a0a09ae135879a85770aec19f8863110632cc2ae85f89107161c17589590fde1fc4135879d21423492431c2bb26ae2dcc40fcbad067e0e2c165834b17010aee60b8ef51bf60cfc35d851b261a3bec69982bb03020d2c23847ed8e8e1fac94c89668a2f1fb440d82b10a2d206e1588eae8fdb1d1c94c82b10f9b1e7c750478f9daa146c76d47879cae013c73447819a0a013c68d47719b8a24dc6ef47339d5e013c77047118ca612cc2c946f1975a0a0c6f642dd87161f6416e83628d071d1c18082b30f1d19661588ce284d70edc13545c78426171a135d27b24ee273c82b80f702d253447a7826a8b8f0eac399849b18862dcc2468ca087df161c1f7459381b611da28ccd4f0bb2365228bcc8b07c23a6225fc4af12d1128625794e0878f1b0c800414382861f32194c33f19e10a4e32c88ba84d70efc4894041874615c4a528040841b19546358c2d03cf0d143e981ed0faa06d61568253029d03f6027815b036a079407e8db71b5252846f6851b1be6100c3df8dfa81fb079c15b83c70e260ea40cf83e1041239b419e80fc83cf0e8432a874706021dac3bc85350ad2079c0828679097d079e71b8e3f25aa146c3d48e450f3a253405f832919e107960da826b052607940f3820d056d09ae0f282f50752067c2508dfb1bce36a422786651be6338c0c0826a89430adc1e3820d87c2122c2a6894d027e02fc10643c79dda4b543d4879d0a9a253409f80bf11e234ca15bce4907c238da0f2c6550e8e0c041e09299012e1dac3bc8e451b5238dc29a93770b02113c3a181e50cc6145a149cded013a36a20f3ce4929423bd20ebc7b704aa1afc03141b583822efc5d68b730382528460483a70caa06d43bc86b91802113c2c2810103ae2f3c66f851b181e100c60b86690dba3c5440f8881093e1dc438886a283af113c0e083a7012e305c3348f15103e220c24f84a10ee62fac24e80a711a9056e167804f03ae4b6c149876b0ad2079c15b82df02b632fa16fc76b0ad20b3c3bc85c50742195463d8cb30c9202fc13f82810a3617bc1b884dd19710ade3bc86b90ed615a432a82b71bda0a0c6db42b7870a0adc7378ee525aa1ea43ce87d9129a493496042b78506428415b8e6c83cf0b3c96d81c105be079c5b942df83822f3c15e876b0ad22eb416787790b8a14d429b865507424b6c6008b73089e52a4607896d0cc62e042c281010d720e1419480d9019e) (ReplayFast.packedGroup 6 0x4cbc0a2856902fa385c5ee8e5719161b741c683b1057a050c241417d801a169435c805102fa31ec6558c6b0b06056a0bec051075607040d5817d00a2161c00685a50d72056a0d5cbcf0b9239a20adc3850dba4b0443d9496828b003402788eb25b61b4c05f85c303c207040a2815b16e631ac63d86491965056e0e0805102b605f65df833b1c59056e02883850b0e1cc43788bcf18121b7415e86bb2162525a027c15b02fa013c682417d809e03f468d4143898621fa027c1ab0256056c00681ab01b2033c0be865500a20e8402787a90f5e1e7444281430ad2078c2d28209295e1b5c7d1866303724e6434e85410a261834045825511d906ae0d5815b9916056c65041ab801a19541d0828104a6095413f81ef03e205f4028804f0f521ebc3ce88850286078c02e8625041252bc36b8fa30cc606e410e84c702ee23f20bec00d03f205f40288097009e1ea43d7879d110a050c7aa81aa809f01444e78205009d05f60be81fe83570d2c1988151035508260288483110a1ebc1028e991fd23712102c0fd0d02377a0fcc00d0caa0e84140800d014a0d2c37b825500c6078c0288097028607e43cd406380ba018c9a341438382050c07e891b17ed07fe0bc810282b7056c63541e38ad21af42d241ab8432040a04bc0971915050e7508e1721422f7209dc569128d014609d8051028607247574143801a19540e083a10e8e1de43b585350ad20724750851b1d4e100c0a180bf028b2f7472b8ea125b60aec70b414384fe0a042f783710df104ee02881c91d5e1a0c3a38ea125321e7a028c051001a0e8409d80e10cbe4a7c1488cbf1cf23bb46fd81c1067a305c1c483068277014444a83c5001a04ec0a18cbf1dc239e42af80fd067a071c3694143878a00343a387790ed61ae429a85692982050c07e8e691daa146c0fe8edb080638b20a1c00d0e8e1de4180865505be31ac082867912dd04ee00681c1078a2dcc60b8bf70e8e03f47a3876a80a30034028813b01c2197c2fc413b801a04ec0d587891dc101460288389001a0e840a180e10cbe0a4494f8cbf1bf63bb4183833f056e3d2c6994143828605140d5c3c501fa025a0a2c8eb0019050e77086830f1d025e1e2800d1942056c106405180a200340ff81c11e3101461e281c117ee305c5b987eb01f9013e74c81011b890036028839d009e0a44a55800d1ace366c0e08b97012e35643df8c42812f00340278051073a194c1488d9b20a6363c28d8d951b120d140c08c4303c60f846a0400d812e01441ce804f1fca1afc362865320a612cca55800d19163a8428d8ea71d320f846e28197063a1a7445d860b0c1e217415489431cad00360a2838f012e0144027800d028606ac63d86dd107e1fbc93b83ea83570d140c081e30562315a0a1c4f3012e0144027865320a606ac0a187bf1cdd050e028839d009e025c389819f0756194c10482b1071e3f9435f86c509661efc0a18db70792065c67e8337063a1a7405280628357025c028804f0ca6414c1a2818103c606ac6f683e11dc906ae028804f068a06040f1838f012e0e742ae81ab0cb1078e1ce8fe50d7e1b14329819711ea0c7445d41ab83020d141609419075602941bf81ab0f363e1c0d641aba4f607e431989cf043203dc06d93a30061050e2ae838f0fde1fc493d879d139e415ca4681ad00c203140608142801b025c0a2838f00a20e74027865320a60a440f181ab1f461bd4241800d10fe221c3ce87f7107e39bc2ae885e83c7156c65941ab812e0144027865320a606ac69282b107b637b20d5c09700a20ac428d8df307b634aa0a2c04f295614f404b8051073a013c7f286bf0d8a05144bb81c105622dcc5d6816f832e009a0a2c09700a2013c3299053038230245b9816f12e205145d6416f8382078a04bc051073a013c148865320a63bd40e08c170aba52ac757856d1fca1afc36284b3197e4d5c04b8e79067a11d4a8387ef017e49ec23c82f508a60ac40de88bb035603dc0cb94730551025e028839d009e0a4432990531dea52ac75784b305820d1428d8efb283206040b780db293a025a0b7d4ab073a0a4475786530ada11e422982b1117623d46fd4097856237ea027c0971afe07240278d66812f072410280971cae322c1318eaf0dba3a3c2c38713075e0684502805103822f744aa855f09261e6c3d087a524f649dc40a87c70376273c39c8ea702de05ac02b8ea11d32113c07d82cd05a1098e0288747080603d43e64139837e18641544097840a322c74781c117ba01441a280971d5e0edc2c382c1073a124c3cd927b24ee06ec4e7816901ee145c6e283bf027108160e0804f17ee32841318787067a4bdc027833d07520144102873301ea100c3c7426380a2013c04b87331a360f6c2a242058e8e3b842468c16835737ec3a3897280a3072402881ab03822e5c2598d4f1ace0cfc1c28c43040a366c2c38953255e1464051902b1ab21fbc3f881810dae198c93d879d139e428407b8d8f1b12144c1f084e31a8108163a384f905ce1ae46c781fd0a36356494c8d948357359c0278d7e80a307240d58c6b0356385c028826309660b9c72481c1177e081496d92f8840b06ac0288e1704c612cc17381c1177e0adc6d48e490b0e194c1c7820506520ccc24d8169043e054438842639c2e013c71641ab839209ac02881c1265e06ac6458bdd1cae))) (q (ReplayFast.packedGroup 6 0x2cfa14fc52517e50a462948d70844b03f40e48aa10a4a121455241d787220c1a07ec04f02d6075c11280fd0522155c12d85291d7e1f0468f42918aae096c10240fd811232ec1588c4101fa30aa112c04f02d6075c644855704b63a5a0ebc04f0112075c0b58e8d1dba0ac46be80fd1a3102ce5bb813516d902065f883e117f5013e148834d02d6020414f804f0166089435a43c99ce21efc77b42258aae096c1d9822503020d1425b815f0e421462112cc030a320e2405387c10a3a0cf467b40b38aae096c1588d8a809f100c1e486b50caa013c02b839d0aae096c1d99419044a145c1c4848b129a153405f813f0502094c05981b9012251e428e43c980ae155c12d82b10a4a361214fc157053e13e40e082b104dd0206148834d02d6075c2ad85f908a6185435a83b307d20f2493d80808793057c3f783c9066e34740f687d5014a1edc37b8f530c8a18943704081876615ec0de926f25aa03dc0b480810a523aca115d289045518560b582b11b01114e22986150b7f14942df46158f82149468b445388a605aa2fcc40300ae21841f0884c8b7f14a475a455b82ae13e40e080e2869b075c1a68057276a0a442ad85bf02d5171e2948bd28b7f096c02b8e9a8ab7015c74844f9898e15ac274434d82d60a44404840309f10a7e0e086b4852305ac0eb829f05210cae1588c3a853f0a7c1588c450a5232643e08c2e853f100c02b8c1d0b9604d442a4291991a015c41542058562361a0ebc205053e05ac2df8089052212cc15881d71b2d0a4604484b3041a0e74148834d0ab60caa2dfc205053e05ac754839d052219ac755455d85622b52256c3e11cf90fae0808b44840b05ac14f84ad040a0fac24284528a7b0ac42948d6e8a3314a476044b78a4a3b9a229c2b1089b14946c8426f8a4a2b5a102c39d0ca6083428c82050d6a5074070827f096609ba102c4030a7a15b432982050966156c45c85170712122c0d780bf08f2378c2268453096e22ec3f7831b056224922adc3e1056215162928d928a7b15642aa8c0d07c22ff228cc1c10032081228bc5251dd112b614f816b095a121427cc525098b3a541f08ea4895b121425644c38a5239f2256c40310110fae35a84b306990f661b88365283a1ad214fc29f02d50d360eb86b4853f0d340448c89056230ac14f8c40869b12141a643b18ab22dd21a6c3b106990f362928c3e869b0d3464643c78a5232021a6c34d0ca6414c1d8c3b10966075c29282b1187d0ec600c93a086db15642aa8b6e869b194c829882a86772f5c1f08be086571494771422580ae22e20b5c225039205ac6d5851f02d63674195822503822e741c4855918920ea42bd81a1135a149419d8dad0e2607946d08da30b62113c2518843108a20a49c2831724f61e7435480ff01f649bc0d78137018e005219dc16b0a4a36943858da6865705ac6d5851f02d60cac5ce8d35189215ec6d385251b4a0cec6d084930f3a21142d88da2867705ac08b85291b3d0cae0e0822582d62b82040d3f902be1c8405384b90f820894040421d867a1472040c081129105ae0b5821d03922bca10ec1c90c3e08720b5c34d0af605ac6e3851f0a5214946fa8dd51bde12146f088df065637f46f485b109462bcc42594df03821fdc3838871175d0cae1d485ab1b720cf438a8baf07121ddc579416b82d60cac28f8525011237ac0e082dd013a2eac6fb87bf1b6905ae02b833b0fc900162bd927b24ee413c93781bd295e541c16d816b0912001219dc40300ae50641ce85290a4a373c6f8836d0676521c0ab84091fca0b5407284ad0c62066c35f8f0b068a2324379436d8a4a015c2948dcf15da07040538ba90f7e36cc1a28181033604fc93882db06bb1e6c3838fe0869b316428f852518aa015c629433b8ab215545d4432b8a3e370a18dc34503021bbc198861b0a25001601e8004860f0d347bc4271873a3c82137c27104de11da175c39d05210b862df9098809b090c026928a85bf03d40af839906a21fca16ec74701e90b462928bd8859b07d4a1b42bb8a3e3a0215cc6db0f7908361ce820c856f0ac45c8429f83da00ba14bc51f0a4a301a135c5790aee3012131c4a717c9095612993a2843b1494576420d8d8e3f92104c2b11a95081628f85250112015c1588ad683ff0cf455a41f98a52149476341ef8a3e02220f3c51f0d69079625981d781c222ba0d5c5670ead05f625986d482870d9c9f84097812e235c4a04097884a10c4219911280a3460c90f404f81b22122007c00f065500360068655009e12cca0f404f83920034028804f2942025c3698931017e050c7478ea11cae322c74c86dd0a363a9ca0c891f028a3a0c3338fe11021050e00681c1012e4cbc36980bf009e528449880510756050c6558c7b16e632846598583089e1b742af831b292e32e443f94191026247c3338145192d050e006804f012e24c407e8c270da602fca5081c100a2050ca0c891f028a0eac0d586dd0f7e120c5fb8c0918021d8c5f54145812212e440c414380a200340278097126203f461381c1265e52847d185870756028c5fb8c09181e1a946004097801a013c07e8d05009e025c0068c2d01fb19543e980a506a2075c15c4097812e070402880fd17ee1efc7344097801a013c167865503ce025c0f28d1a809f00340e0865500a21c4c02785c30da6078405f88eb25b6) (q (ReplayFast.packedGroup 6 0x3062ac83a90af60d3c3f787f10fea49ec3ce881724de06f4938948d0926164407b8061026602fc06280c1093e052c097878b013202443ae8031013628f21a7c47519fd015602b9419071215641d4857b014a0d3428e816902fe49bc3d4927b0f3a210ca4684930b2202fc24f812f0216015419e8e6a82c7023c08f82cd0382015c0b1926f02d233541a6c0a5293d058e93d87ef02c50b3608f808f059a04840e4809d03a90b36047811f038207241a6808f039215ec08f82cd052607542ac81c90ad20e7436380f520a6083416e84510d220d3c2c883e7014e112a1a7c843108a49dc3ce849307f23a32166c2cd011e072408f80571ad2015c0e4857b02be0d3c8178e9b0b623a421a7c843108a0d7c3ce8eb10926044c74842cd823e023c0e081c9059a0d36093805717bd0b3608f808f03920b340ea8223842e02941a88719073a03d482982dd08fa1a1c348864d0dea0dbc3348222859b047c04781c906a2029410b82cd02be015c0cd81690af639641d781bb0f521e74817831d89263a42166c29300ae35a214bc51f1b2d089628f8e8c824f147c5ed4121a832057c1608345077e3ed40c0885d11ea13b40cd86e70d92049c04c812103d2017401882ab0c6e02f210bc3510582084c8128fb5266e00c4085825705d1075628f8ea882c72e6423a8d5a811f07bc08f871503de163c0e78633089a047c263835102c6057c1c883bb21220d3c0ea85530ab2505c2758c1917a21b74360867101ee023a0eac217052e15ec2c8834f0c661134a0c811f06a2058c0af81d50f362d6c11287af110a478c58a4225a0ae273c0b480f70336027c0558095116a238c018950f044a2cea0eac63306a2058c0ea811e842f163c0e7811f108618cc1a8816303ab057c1a78b5b07760e4493b927b256a14ec10b81d4852f058c56e421da4ee478c566416187360d440b080012825075616686c105ed058e08f835b02c61b1c0af863306a2087423e82f706de0b141068ff706b105861a8839b0582409428b8fb502c200c208fc11f038216bc08f81c103de0a5c18e863303aa1554435844d070e242c58784d5169d07564378633089a0a5c18e83871216075440793b110f218ac055861d0bbd0c7632f811e8617215c74e4297823e0704137421d86a207d4a6641d5823e0704380411f83aa0f340ea821d052e242c0ea8667052e08741ea811f081619643df8544852f147c3f342938a3e35920eac1d52a12075410e829728b65064485811f10a216bc1498c1d05a2124c246879b24ee1c1ca674293873a194c149856d1fca12cc1a686bf021a065c06d831d0d3a11e4082860d11f1047e1ce83450e3215d419186bf05823fb4a098fb5077e060447a811e85a3214463f895b19490a5e1ea882a83ab075416883870af608741ce8719052e242c2928c0d0e5a13549378bcb02d20d142ba83db06150b4610e83d505a1075629281d5043a18bc1c7839d0ab213bc2c9857b0e321cb493789cf02d203dc318834d06ba16fc3358e6686bb0ea4249835d091918c631983db101d18be1c781d50a4a08741ce855909de1efc2c9c3a903f22d3c053851d067a18c441d862e89df19f43a394a7037e186430584ee861718e40cd41398cfa1d1c09c94a683ab087429283d5163a0f549bf851f1d3e50642bd81d51d16124c3ce88450b623a520eac4b90ca60d340868592800b15ec2ac88790b220ea400281d5061519ae05383450aea066a226c3bf0cd5087622693ab043a2302206c58d0362233433e840c87934e6c1a3421d843a21bc0e488090a4a14a41e48ec51076349a10ec38f069e21bc40483a90a4a147c2948ef11d8a16ac053821d1ce11036412869d0c4e10321a7c391069e3e0a335c2130641199e2928b9286b70e741ad92ee8c730b041a286388cbf070c23d42918a4a0a4232cc5251aad18e62ba9010844b02fc1124633958a07bc02b88928c631494694462f8a4a39ca30fd1e3196d18562928c768c1f149472945f982e20cca277c2a909de1a822f8c71503dd178627888390c1e1122119c4f1046620e22bac2c11f6a145c0a7455b8af6230a28cd45f0c59145e0d38918823f047c0f541ff83fe2ada268c53509d50fe674983f91c9d12de49a8b34864b0c947494485925e2c62228c72b0d2a1cba205c5251ac5044e33e85670b1a4bd437186e902261ff417886c925010596110840a81a315dc228878318e9026e12b810b08aa034405e405581b600c40b2809b00a911462ba87168467186428942238492092c10a811f090a092401882330446085c31781e909a218e2206c3c30e761b8c25b42938b6616d414941298ace4004a9684730992044a06fc0df08a2103409444f9a5be4f8a25bc1e910ed121604d892088a7517c4cd408f872219ec2298113059a0a941558677011e1b240fa85f0859b0ddc16681e888a70e44345923d05520ddc12c860f28be01721f4c38f0ab206b21e9c3d30a1d0d36259839d0ca63f9436286bf032e0c74154869d0c1e0412183c25107321f3a112c2572745062e07085e081fb006407e81c90111006607e8225039205ac18380190aae096c5a2401980320c1c1a781c30eaa187c201845b01e21c04459826f0192124c8a5879b0f3a413c0c5880e860f072455581c90c3e16ba112c0fd039205ac11280fd10020c1c46d8b3c860f1214292870107c2) (ReplayFast.packedGroup 6 0x3752068c05500b212cc04c82e7013619f415480d107520ec445a800b0f3a1fc4a89853d8a52388a1d8c0a7095e474c221424d8a522ed2068c4b301360b9c1d88b7500161e743f888450a3e03442c88223095e32ea111c8a3094a3262068c57701a2021c6324099813215d411185230966015412680a7089618ac29e85950bbe0f8419f8cec8bbf0cfc2c9c2b11aa514f605383890a4612240b5424d849a164c1f0853c8b7f0ac46b745938a52164a126c5590af6116c0b585bf0a3e14a412692ae8b7f14a46eb4593856235da111c575013201642d885af0b2605ac2ec8baf022e088a2d8cba30b27164c2d7cb9b05622ec22c9c3e1056d15d604c85458a3a12cc053844b0c56306a28ec529189a0ac461c44cb80aa155461943c985622d8204cc4b300b2026c04c83c90712002c3cd879d24f61fc4937951f02d20cdc26580a7089a112c22185fd0c56474c09482a90f2619dc198808b069d132e2ac857b0966026c005879d108a16441c487f12a3e1e6c143845b00aa147c294800525390f2602c809b09660f24053844d088617f48e98129055219dc04581628793016402a80990a3e14a45c68bef176a2fa41c392af067e04f21b7c5d9180904f63f783c90935026604d84b300aa230c0a3855900161e743f888450b220264053844d088617f48e98129055219dc04582788133228c2528c9b255e3182005c55924e2523409f80bf001604bc0488099031a00c40a884cb027a0dbc1bb8f30828f2ddc02a8b63013613f4226814689fb14a45b444ef9196124a257c0a7095e110c38d84c70b1a113420081a70799122619f851c88fb14a45f7444d814e12bc8178443080205da211c79d08450b36883812f014a50c20b9c5590aae2daa0a3c5d916e1016602a8059114220ac2928bd91ac605cc74581470f3a21144278e9482e7358c02a84b302e637041668e7f014e3a5496a87a90f3a13ba166ce9505230ecc08084a50f4d05ce2598e150af63a540b98e7f014e04bc05f87b90f361e7493d9277108a164437e8ea502723a8a0b9c40f26fd044e96a884f1b79024e42786fd1d250166049811300b205cc1c483a9067e1474053829082e701542928d4c80b3044c1d4847d0a4a01640b982b1059a0d741d4844c82e70ea40b982b1059b14ec6ed417387120ea416685930cfa04e40b942cd85fe0ce4166848d02723b5a02cc559075215ec22d805905621764a898529049b09343f7444d889a0a1c2ac83a90af649ec93b926f0e6a13f4a898529049b1fd400293b280b312cc2928059056215641d4833f1bde541c32980bf08ed016602a84890cda19f409c824d05521b3c02c81739ce223ec28f8ef080b3081c1c483a903420bfc15e8339010e177428e87ef0e061bfc02c90cb02e512261c4859288fb044c02a852508fa390c2aa87bf0a52381470f883b19dd11f602a82b102d604e4720400587120ea42bd927b24ee00140de8737091211f2089c1130a8a14945f98553109e2ff22b6cbfb109e30122aac2b102d5044e1d485450ada1554a03844d24f6044c93d926f02d249dc32984b3075215ec09c8c0d0bb21cd460386d729b2510a2b6c56d0a8a0ea42bd85910a4a11341d4857b24f649dc0de85750227044c5d4457597fa1224a578c0d0272302a23ec3a90af649bc23e81bc8adb15142a9c3a91039151602a85251775137e1c3884b0fee2dec4af84a9907e2eca23ec0610952208c3c293c109bd03be28f8e3c812703bca84847d0a8a024c2928c9d109e329a2a2c47d0a4a30fc64e8cb7075614ee19f848c86db213c5b640ef81de149461f836d0562314a1b6c139196903be23e84b306da54242e583ab0a4a30a405280ef025d145e05384ef919e543a23ec05508f3149463343e9828e358c8508d44828f124c1f48e8b028e384222ad1e31789024e42284550f3a024a09cc66d06d204e21e0c3c106691156422884b0f3a1fdc8508087056231dc61487fb18a511363f795128847233ca46440b86863a221fcc24b26e90f362b3855108aa06aa1c8c17709b1082e1c5871307564bfc105435b90a62cf21acca9314fe176454142d98ada194c36b842285a30d2ca6242cd9b2639cc76c83a50672123214bc4a3062d088e5ed8bab05622e52090c92d1749047e422879d056250ea089d2d517f9023e56a82b11635015616780550a3e03f202ac055023e048404781c102262d7c1c38b75038202745b284d505ba2dda089c08f0226085c1118055185d044e1118055022609e628f8cba8227047c13c822302420e2402a815f18fa0e9419e84d5091a33040898ca284f3088c02a8c4484470154090811f013a015c0a5838905ba0834168851f09aa31e20a5c51f1881048602a811f011e072464681c900ae030628f8c88811f07bc08f80571556015608f808f00aa030410b809d04f1030604781c100aa04845c1811f011e015409082cd029603020b1c51f1821052e1c381c10af60d340b488bd0665030602a82cd011e047c0e08b9901ea414c04e82dd0d0e2e2c0138b9a80ab023c0608217023e027402a8d2c8183052c02a82cd011e047c0b1812109a60b3c1a780c10fde0b649fc4163844615642bd815f069a05a493787a924f61e74421948d0926164405f849f278a39ac4548edc8297015414b81219e5a047a02ac2cd011e0b3c08f84d32832015c090816300aa))))) (q (q (q (ReplayFast.packedGroup 6 0xea40de927b0fde0154a89857b075206f493d87ef070e1ebc4428bc316f612a4a5786630d4d039e5af80e7079212cc33e80c516e9039e5af83c9028e5422062c6530e8e1a7a04cc0a7094100162c78005039d01660648acc802b1e6c3ce820529fd001604c8015000a0164062855901ce04e4112826584ca3a6a112c0550e161a0c14982251c263a5c2e88e50844b0c744278224863b210c422927b0f3a4b542498dbc856f384412d816a84cb3a4412d8dc68273039c0628015000a04e474d8265108a0a460ea8d6884cb213c74841d58f3a0c72073c0c501320054002805909660b9c073811f823e12bc0ea411f8ab23a6c6e382911d09039e02c80150966001433e82a90762099402c8015096619f415483b105ce031404c857b000a3a6c0738e84818b026400a800500b22f5c0628bd50aae096c5d0813917bd031625982e717bd0266002801500b2026406284b305ce323204cc139191900560028099002a045e19280c5056e045c08f8dbf1d12122c1a1411f87c213bc6de411797422f5424b8bd6818b30dc6258c83190a047c42740158676156408b81a101320014a6b805909a601541928713076e031400a898f1abe351442784a3089e0e3428f8843108a1e9c18b882924f61e7407f80fb0db2415c0d681370981031608b800501320c9419d855929ae016474483430f361e7428f9277108a3a5ca57830b0b22131c26b8663077e127c1f394e9014e04bc29a8770802b0e3c1db87130ab206841a785910f4e0c5c3bd8843108a03fc07d848f24f61f843ce94ed20ae543c3548501026e031400a434f8ab2127c10283e70f36145a192c3251d26232c74e433b822e026400294d700b22f545f08bd7076e1c4c2ab81a109a6213c251844f10861e9c18b882924f649dc07f86a920ae140409b86050f2a478c0ba4117813200145b380c1986e320c249879d108a213c6424099800a016404c80c1022e0cec0598e9b1b8e0f84758433b8ab2082429482cd895a36ea15bcd3907c23582073c4a501cd08266e48e8705223a7208bc059000a0264060833b174103065b38c8f1896156428f8c89190a03046408117191903061da88d28133001402c809b013203041048293089a09962948d5c8413026c25994d701ce0824132844d03a9099674d84a51d09082625980b30242130c1c78559040a1e6ca8781ad017e04fc9e24205a4f649dc37e41278a52383a090ce87094a3a72073c55900aa1644422879d2a1e02fc13282cc8183016404d80050b8e113409340b38966029c2fe85670ca61d6425f409980b2001464680c1022e0f1a002c05901320014059820901ce048415b82b10ab2096c6c5851f0e16081215bc16b056e0d3c4278d3c869f212c3fb8d43010e1a0c69b42b782d60ea429d41218242156415b8d7905224b546b687a9014e12e421142b7856204866f0851f0e163772073c2090166001404c80591276155c2bd80e704b60ada073c55700aa04842c8884b175e1fdc34180e68413001404c8209069e01541b683a7056230cc61e881d109d0db661884ef18a10d3e04c8005065508265af8b6b02132d8408f836c8167001404c8109014e148c059834f0712129c244855900aa05ac12d8208894f129c1c485230911129e02a816b056235221a7c0550b5e0204079834f056e2e9a059c52300aa132c059832b04c62074064884f18790cae1958c4e81672dac0598b60825330c46238135187904260028523013204242ac851d0af604a426f881d0b22213c25385bf1b99137e29483c19b963aec1f08eb2825301540b5859307c214a470e410980aa16c409e408181022e92079c16b07c22ee2005c55704b5001604c8059000a19f415483c329d2002c05384b9025e542c079810929c218ac2fb85e0801704e4a0b812906ba0f041d4857b0cfa0f0ca7485530b22127c005879d0fe2544a1e0c57b00aa0dbc1e08591109e129c70e43c180aa21143ce84931aa10dbe2948e1a86bb0d74656884f108a1e742498c4486bb14a46484129827222d2002c1290972029c09780bf00b2103c04c805506ba00a41318005075212242a98bf9109e300a1aec4b9014e04bc05f840f00aa15a413183a9000a0e14244838500aa02fc131857b0aa60d74427836f180a2ffc4a9833f098e2f248158771077e198c334435d870a2fec26a85d9067e2f1c5fa902b077e131c33194e90ee1001602a82630af60a1c1e08559291a1e6c3ce88450b2200144278d4b06ba38ea002ce310a3e00121e0c05517722e245db8bc3070e213c26a851f09be2ecc0c08bbc84c705cc09e948d0f3a1fc4422820b04c6213c9578cae84c724a4a89420b98c6213c632413d96c62dac5bb834f16d904a604c81290416098c09e85291ada35dc6b7834f8ea24aba09ec389075214a429d8ebb0a3e0cfc957813d1d6d098e02a82630a52351a131c5291c4a0d7470d420b813204a444f820b0af62f8c2a98591109e098a105c055049904a60b984fd1186015409485911146128c2528c9082532114425879d0fee03440948163a55e311a094c79d291a49c40cf849304163292068cc330926318a04cc05900aa12cc04c82e701a215d405384af0762538422584430bfa04a403e86270c5611bc36687a309924b2c09f83c102c649c4948834e8aab01542aa8b888aeb12cc17385750a520ac46ba45758a52) (ReplayFast.packedGroup 6 0x47e59e8767168d044e06a8109071e156402a80c501ce0014a558053038607643278113027e06b40ae851f0112131c80293730d9a3c2c38e845f079a163408bc57b168a00545ad411389da4b2c26486cc8213014c00281c31522014c00280c5072e1d542b4872b296a1b0c3208109121207ba084c00500a603540e180550eaa0e5c5498a7f07720e2c1dd917510062a02073c0c5000a014c0738529165e1d54a558569296a2c9c31e87671651039e029800503862292071d467220d03560298aab018a035400283970eaa15a439594b50d7a048c31180e3122202ac30d844681c7014c54a40d580a622aa062c005038600140298525154a0314a558b4c818b51542bd84b70f3a211443a859081834e1c289405383920012014c0770bc1001600280290be200a4029847a813317ac3664075832a1022029c0530052026403a80c10aa60312060c02900ea0302029c02900ea014c56940c5909e2b52060c0551595026603a8029152d01d602a80990052030403a8b07111a1fd440b884f168901d6060809900ea00a402a80c5111a1fd440b884f000a149459f815909b1031606287f5102e213c57f40c5870e0ac441f816b15ee2acc41d88a6818300a45558029013201d402a8a9b01820ac49578a9912162ab2060c7f5102e213c55140b38a4a38a204cc075000a1c54014805301c5022e1d38c58810f328c2518cac80a7014c01480050a4a2c74323889c80a7014c0148005010e2b7c14d8adc810f014c0148a970af601545658923000a021c0ac856f03462b7438c840901aa176426a92af067e022456687ef2056131c16a834724f6198c56a831f035601e428384e325aa2b22043c053005209ba029c00500a61c5403a405380a600a4002829b10dd014e002805300ea05648174075805207ba029c0530052001403a8525167d01d604387ef24f64b5403a4087870e547c19b805510de4ec444980410f9101d61c3927b24ee49bc0b48525169e2bb426a94cf101e1b5c1688abe80a700140148525154a191c4554029838200160628559010e0a84014800500a61644422879d0909001601480870542031400280f70182026403a8e9b05221ea442281130f5221140de884f075e393c28f87831d1901d604c8087018a00a40608075000a15a418087470e160894085810d298205dc29f82bb09d622440454099810e031401480c100ea0a842ac819f000a03dc19281170e26042c0868177076e273c33887a70f5249ec3d787b10f3a210c442840b109e52bc6af84810a6613d474684d903a901d60148087054203142ac800501ee015441583e90f361e7493d8845139e06f42c88325075e0ecc04c80751d36128c7484099822636fa03ac7eb0c1d00a62c781cf01ce021c062800500aa042403a8029023e00140438109021604340bb8099205e0aea014c055000a021c06282a101ce042403a80290ab203dc05980d1037a1ea43ce8023035a02fc09f852907ae3a12059c055000a021c06280e7021201d4259855901ee042c08681771d62273c3d4879d004602fc9e240758966156407b865301660b9c0908711021a01d403c8209057615f433841218ab2051c093838d0242273c33887a90dae0ae43ce817b035e1dfc9cc41218242241472d4109800a042404388088253149470a40e7810e001454e8109191903461db83b31b910316977808716ce001407b80c517aa03445ef8bd70aae128c12d87a717420ebc3f58bc481a3021c5f0808716ce0edc0628bd50aae001407b8bd709461e9a062c087000a04245ef4099a05e0262043c58f039e039c0028087018a15ec07b83a9037a49ec3f787a90ab24e1402a80d12a2635242518d4a81a30ea43ce80550926544c24f8e2719d6129405290eb1c3503161d4857b01ee06f493d87ef0f521e749388559291a02fc9c29513027e0154062853d0a4a0f5c72040c5893e194c23b408781ce0014062808701a230ec0948525187e3114385814a81a3039c0628005010e0cac158836c810f042c08680d102c630ec61e884f10961fdc0438139186a1e0c0a5416381a2058c111835d02f21fc43ce8493194505e60438179107630ba111c90b0fd605e41d28339091a147c64f417998e613bc63a416381a2015413180c9194a14942ec8c9d193e0e4465140d180aa034495b820a821312cc329811d08ed03162a280e7000a042c08680c5021105462948c98818b12cc33e80c5275605dc8178278827301540b18c328213230c086810b0712156408481390fde1fc43fa92770f3a205c938948d0b2204fc05f815107ae228c11184a50e22326c0a384d518e105462ac879d291a02fc85084b30b96187ca2d8151299e18540c082d882a31e748508cb4827312cc09c817702a2051c136415190a2544a0a3c17902a104e695785ca82130e2402a8c6f021a015460f84d518ba31b4812871081cf039c00281090af603dc1d481bd24f6210c3f780550272213ca898bb882730154a898bb68213039c5af8b6b027204245b5805516c62db44278b7510961fac3fb890e8273039c02a813c81cf4bbc00280f700aa039c2bd83a9037a49ec3f78139028e544c2aa41478fde12cc33e80c52a262f0209cc57b01ee0ea40de927b0fde04e40a38b9b170e0f845c8414785622ec4957816a827315ec07b83a9037a49ec3f780550272544c5c441398af6)) (q (ReplayFast.packedGroup 6 0x2040688019009e0014053808703ca024c6e48e9300163a72049cdc707c23a6a00bc093003202042ac8005002e147c06a81e50185005e0bc804f0102024c00b816b000a19541d080190972029c2ac80c7017e0a0409782530232051429280ee802f05ac00c8559000a062ca5085690b4a005c05f80c3018f52343cd848b24f62392049c019009e029c04080d1010e149428f8093098a3702049c005009e0b3c0f2857b003215642b485a5002e02fc06c80cf0f721e6c3ce927b24ee21142c880c701263a72063c79b24ee15ec00a8e970616120c0a386d71e1600c200bc655074212e4053828104fe04bc1298119002e01e428a936a810f0cfc2ca408183920204043817918d9021e002808103ca0064646855b0ab2022c04385908103072404080c7020b05e462f40c7800a02040bc816b18ca31bc0f2813518c5020600c8559000a07940408c8f1896320c64283b50b81020616780050caa0e8402784b9000a029c00c81a904c602fc140827f025e094c08c801700f21454432404f8a520014027808104a200640e489330cda031c07b8c991c460014063838d1d0a15ec1d4895c809f07242948113020a04e4279804f1c4504160408529020a044c08b8dd5003214a40e483b3059e26c47428595014a344209cc51f01aa388208bc5250a3e3b142fb8ec88227020400281050a520e843a382d31e4215a42928ebd1b9e002c75a410582a214a4040800505a615a42928c94818f0e8432a8747120e045a031c6f700c5030e15b8e128117212c3fb808b2a2502060e485290102031c76780c30032326473187bf1d09030e00c8559000a32641db8579000e0efc0fb8eff1ede044c4218221043e030c2c884ff28d60dbc2518e1c818f14a4002808104a200642ac86d311d600d405f855b018e3a1c64d8e6507520aba063c3190ab2031c08287bf0dba0f9c18b41058ab2393472e80152919031e640863f18e102060e48529018e020476740c39d0a030c75c40c78a5200640408e871936375c1c485231d8615ec080800b27023aec0fc833f041a3892040c529000a00640f292ad01020b341e0851f01aa030c0b584971c39030e3df85590a3e0e242bc8713033e0cfc957950705b60ccc9c087ef0186031c0a0806126921f843cb40819902324c6268135192100660e0801880af38e471784971c95006600c81c9000a015c25c80f30102094433e866d01ee04143158cdb02950416089814a810302040028057003212e407981c9175e079460181010295020600c805709720202079c3a10caa0c043a382d30e521a7c35185350bce19e4315810500ba420c35683710e8102060028b750caa1d1c351862b16b9015e00c93fb0a4a14a45f6870b17cd00660e4800500322f5c5f08b6707c22e8402b8843109e2f540c585c680af49dc77f84548033001402b808101e6155c09e801902fa094409c413d831605ca079c08100ae00140798bc30f822e12079c00500ae020409e801904a20ea425c80a70a3e03cc1cc87c101fa50740b1815d283224540978145020505765ff8c11094623ac3b6831681e70ea45dc8bc102fa23ac251821b176500661d4808102f6057400c80f2827b2d8c28f80d516e22dd4070d419028a247a040c0570972029c1358005059e0e1419f81ab0aae04f41d4938101ee04bc0708bfb010217640d641ab867e0e1416780570972029c1358005027a0ea49c0951f0a4a147c07b87ef0fea04bc93b881701c216442b6820512a61cd45ff8c0317fa2f2436b83470742078c0a38f0b07fe07ea09ec18b027905f612880350b86058c0f68bb680af4fec00284fd035605f445b824d00ae22d20bec2510a3e05f42ab81ad17f600d460c41ad8752544c3f7825112a64ad477f83d9178d05f61d495130fea205c0be87ee8357001427e83a902f6057427980d501e6544c3fa881702fa155c0f2808082fb09ac294859108fa08145f2417b87521fbca89817901e5057693d927702ba182444d41798a3e03520b1c25117f204ec14f4161868a0f3a09dc655027505765d894811755052ea0b8bdf17f22dd432e8c028227195c017811301c250a209ccbc117f20e64a0e40f396c603cc5e140038e360f0c07e8d3b036e245431e865b0236000c943412786ee2512090c585053101562a08054823f055c0b041178e8e06fa089c1e502f904263a383ec81a30ea406840fd81b20c1a00cc4f30031039e2de82b281af52ac17140d5859e03f2062c0d704a9015629c81dc80a71c740ed400580aa00140298adc800b03142b480050226101c0298089000a0e5c062856902261d2c95e846d0d7a0ef406a80e70386015408b8683024619e4311873f0c322444084849f0d4104262bd81090b22210c93d87c7198d045e0298005072e03142b481130e964af423686bd077a039c2c784bd024619e439f860b0d41044e06a8005072e0154073805315be1d5456a8ad307c2213c5648843043a0d2484841098ab2155c5c740e781ce014c02a8adc81cf52ac0024055800a031406a810900a6044c02a80e70a3e022426381170ed21d3c2c6822b12222b1208bc5591676045c2494055818a03540848053022600140e185690eaa52d431e851f01ce0e5c39586bd0246188c07880550112101c08f812116662224064879b22ce49dc381848282431d9c1f08afd15d20eec99688031615) (q (ReplayFast.packedGroup 6 0x1c62c687910069002e01b94a30c8216842f5801700820e8c2b880570112068c0cd815503660564a7186d10896111c03d86b10d121004a6c800b04960b5c063825700a6035405e4037819a00dc410805701121d1c348860300e2063406980e58e2a538c36886ad01e5034e311843d0a261c548b986e70da101c603880370d22180c34587471042005c020805701121c5436880d30d5a090410380c70cc20342038c0570112005c3a380370d2e1a2c063862b0d22180c41083a30e32068c38a84430da2100435686b100e205540d9814d030e00c4a6c8257017a0e0c06ac29d152a03bc0124071888610040cd8409030217cc2f082a8806f000c00b80570112035401b818d0326102403892db01b2060c04a80e526d2000c06c92db21c2031a038c747020a035401b8017008201c2079d1d70a2501c6063810d015a2a54012807101df03bc24d80f2821b031c12182070426034600180d0820b03543a380ab01b2040e00180570112005c9ba8a95004a4d5c077951f0fde03cc165835e81e7000c69940d580ae022438a80170082035412580d881ab03cc00b8041074615c412580d50206114404b4103802e03cc020824b01aa037ca7183f9012e1a3c07ec2fd127903ce00b804100ae0224225844708020ffc3a3868f04960fe40798181030e20e420485f3055103ce00180170082092c02b8089033605540a6803104ae2a5417a802526ae03bca8f87ef24f606f407b82a905560efc11940ef800614ba070c0030076488206cc0030652341206ac0031a1d034e34888210c06538c31640d1960a2c84589803b0bb9031e0018b21018e2b6a066c003160a0cfc59040c785622bc200bc1c3002d030e69386bb19e5021e001842f1a1d020600181108053000c5788b5915523fa45a14017838a000c5ab8003004a00a41cf81a3160a2aa419f8b430b0a16ec4208b590d72170c36981e10bde034c0ad8017162500a60018b21160a0cfc1c28aa915e2000c1d3802880af070c00cc1c5003a021c0e2815700321c64204802500ae0204160811f068a175a040c003038a1c6402b8adb070e020202bc087038a00640d191ad0a36015a059c3bf043e4e5c7da4087838a000c58281c3010d029e33e83c304260d2c33093eb054e1bac12b877503d1021e04385d9004900d62b881a30b42528ca7182350069024e73b85d11979021e0018aa916ae2d6404385d11625021e1d18571127200660e28018803b000c5ab401980062bc400c80870a360072043c0190386000c012804f05820ac456d806b158502065548b130b020cf42fc401d8386000c012804f003a015e001815715522d5c5898b4b05be102419e86df04f61b2a027c003160900d698781228053269c5a1402580062c8200cc003003207145784019838a000c5ab8003003200942ec8b58804b000c2dd801d85622b6a00cc1c300060714590401784a20efc3b2819704a20efc3b292ab044203340ce827c800b03dc40340038006079c002401587d62bca005c1b9297200c2001c1c9002e013c05380050016000c33e84b9005204c2001c015002e00740028003003207942ac8eb1076e39647488e9b0dba0a5a00ec0190006001402780a7075202042ca833d1c161f0467f4017802a006400180050016013c05381f7003a005c40484b9077e0944053814700ae030a00bc08119e50056002804f010e031c00b800500160064001804f014e1b4c47580bf004a1f0400a80e1279100562bd855907521654a46833d19ee00546804025825215ec2ac83a90b2a523419e8e0d002a380a00bc0190006013c05385250102031c00c800311a215ec0058559000a1b4c05f8e95002a1ee2001c1c90006323400280170006317ca50882a800702cc00193aa803b0e641288345079e000401285fa8007006400b80050016094401a8093003a000c105823f18b9024e00c8017000a002c027855911d621443698093038d02ce00b8005001602cc068893318d9034600c800518da034406a847518f903563f792771982478c63e40d181fa051c1a289150bf60f3a059c0050016013c04380b2802f005c6468005009e021c00b882b018f0014005804f0167163c12884b90b86078c09d81f10c56065c495408ba67a19fc26e40178016001404580170a4a0b3c128804f014e19f425c866d026202cc014c2510cda19f41e180290c56209441a84490c8a23fc27c40b389721e0c02b851f1961022e00b80190a4a0b3c65a80b30115030e09782a5043e040a059c019000a002c02780a7035212e40f2826300ae233a045c38d1982135463e4057821a042c053817729c213b4225818129d611bc1144017800a013c04382cf000a002c1288035003206a436980bf04c5002e0e480190116015c002804f0ab2147c06a800b1c26062c15b400b81aa0014027801700ae05ac04583b30032029c2ca833d0016030c0f280b28187062c71585f71c01002e06a816b001638d470185250bee38ca049c33d18461f0462e408b8392015c082804f002e015c045851f01aa11e2045c019071200140c5851f01aa31a410585f71096109c62e4087897203ca02bc04f002e015c00c80a70ab200140e484b901e602040c5826481030ea404340578392001400b804f097203cc0c58c8d011632b44278ca2802f07240408017012605ac002851f01aa079402b4093802e) (ReplayFast.packedGroup 6 0xc38580890dbe0c54097415d82ba1ae40018119021601ac0a88025074a06cc24681fd028e0bac02741b3804a06c61c4806b035d05760018119004a042c0a8803f01e20574324804f00a6000c0358351229506be01280dd007604442c18102805300ec01441ad85ba100c09d81ab8a3602220cbc5850209062e0e0800482fb24fc8eb417b8aca000a0bcc2e1271105760a380c9021504fe09f815c82b3136c0ac40518eb601420bbd26310d901f603e833506124eb20b9d1fb2416118c8a4411f868a5112088c3ab104d033e2b282be819b045c0018118814f04440e58a7a80030dec00082f28127029c0f680930702033c1568956818f01ac001833f0226085c020400b8016073a035c02500d60cf40a8406b819a0b0402981cf00d6047c063416b8abe0324094813d074a541a0b2c0f3115204f20b1c14b25aa0412048c091014a089a0aec54d0291056e158814a82b310ac3fc87db0289004e1df86ef02c9003626385650e3216240ef8013124e154431a826105e2083c1a086130509000e001800c8077000c01d41558006460a0a8c003162505360018af08297000c6fc414980063b7a0a3c00316710516001852a8283000c730413d800639da09dc003169504e60018cb2826b000c779413180063be2097c003155104a60018eac823b000c741411980062b6a08bc0031b31044e0018d308223000c5cb410d80062faa085c003151d04160018eea8207000c5a140f3800632f2077c0031d9503960018efc81bb000c5ac406d80da21f200bc3bf002e0df412892b901aa065c3b280dd04ea1a14109834b048503761a580dc81c31b3c35b40dd8c964ae400b870501aa065c164827f01ba042c78880f704260efc11d868b0d1a18ac11e92d70fd21b5ca9c886881bb005c13f92b901aa065c164864b0426037411d937103ee4a5206ec017257203540cb82c90c96084c1a593710492029494a40d58ca24c4200bc0d501ba005a06ac64b0f6a047432540d38e9a4a62068c00303963ab205ec71d0e3e0172053c1ed07324a3c0da941281270e641a8927f0baa0dfc31282c5033902363e98dd1251d005e00b806b0586211a03ac43504ce09a489c4037800600347564005800600140e5800d1df1001600281cb006e000c006804100ea024a043c003182901d6001800d008201d419f8087197a000c2c083a9001a0e1c43883330fde05a493d880b01ee257c69840878006029c5c04075800600341588df8806f072c001800d008200dc2ec8c16806f000c77e8003067e1b6c03a4005806e0014001808c800b000c05e8087006e072c60a8d991dfa32f419f8385000616047758003075221c44d387ef1bf249ec12880050cd902f600180370396391a046c1cb1df1021e01b81cb0082000c2ec8ef880eb028c65e40418006391a01bc0030396003201ac035006d00e60e2800a806f16a4908870724b900d635c86ff0b521c34909400b803a00e4005818f00ea00d42d083a30ae2005c02b80890e2a538c2e2807b0ffe144c83092e0806b00dc00e805701121c542b880390b42538c1d185c500f6015c044800b031e528c2f586d1099a068ca6c841b002e01040cc803500a501c62c683c303620a9c12c82f0807300e400e405b80062cb201cc747007200940018b0515522c4c4a98b588073002c1a58052806f18ac02940358696091410380d08017005c02b80890352002c01a818d032600e401b80d90e2a000c3679183235246f4387925f092208dc8f2814923e500de01c803680a3000c0284039800600d40c6800b00ae02243ad803925b6036437680ab11d2144a01cc05701121c54001800b006a005c367918300721244348825f1b3100e6001803500161b3c8c18193232e015c044875b0b1a005c908805b0e76486c2fa9211056a47fa01ac0cd006900de005800300ae022401c8036806b015c044800b006a00e4001803680a31b3c028403786c2014201ac0030016015c0448037006a1a5c01c8361230644349068433165900e638a86ce806b00dc02b808900161d6c01a80390d9e15ac263805e80b706c4063403980060d848c1910d242210dc7654035800605643679183221a484421b8034806f002c3ad801700ae022401b818100721a4434b8623081a031a01cc057002e002c3ad803700720222029c003158500e600187150d9e460c90884470a161c0c90e40378006103c0cd815502b21b3c8c1910d2366016c01a92110d2218ac4b192170072471a01ac08d271a21642d4873b243617d498e91fe8017000c02b8089006e1684a5185eb00164b6c06c8181006a066c05580e4806b000c01b94a30016190402b808925b6060406c85a10bd60e8c2b881b302b2538c368807b0d621844a6c8331065e08641b881150619002e01b85a1294617ac02b8089001606340728057011200dc0058193081201c40558102801700dc2d080570112002c01a8181030e1024038871521ce038201ad4a30c821ffc2d085eb002e01041d1857100ae02240cd815929c601ec289939b097a4f3c1238086801700dca5186410746015c044800b0d26188c107844300a6066c01a840880a7015c04480372946002c31181230ae20e8c320807b0d0a0b5c7858017034605540a68031018e095c02983bf01c1002e02b80890016061c26c8057011200dc00581870812111c01ac5090069)))) (q (q (ReplayFast.packedGroup 6 0xdc0e18003000a052c15880cc800b000400181130002024c1a58001014a000c01b800511f61634017867500c5070e00080030f0600dc0028161842e044a01bc0370001031e01d849880eb0d140b080c700e906fe1d4833d134d021e0008003010d06d600c859b036a05740df414da24a053492441bfa23a04fc92541bd897a06ee25c84b5000106e688b8147223906de8938171222d06d68938157223906ce0ab8171229906c68a7817122bd06be08580a8835b01c43ee411182221fba0d5c75b005506a625a8038834b07340004139954a072c09c412f826a069458e8001025e12c42a0865316fd06960008589035504be58c80010b1202242c58b251636113c54e83b7034206940978b1c834b04d400081a51506157c58d844f1e5a520c56780c900022be42c480890b162c9454e83b70e2606842b987b90f3649ec41484f703750696000858900ad030e35c95210185068e0d381a5051d028e0518a90833f14dc11491850151028e09a80a316b5065e55b80a3158d062e0c58151028e48ba0c5d227023a491a0a2c40f0289061620783f082f7103c1fe405b885a016a0b8c42b00b505be293805a82d710a402d416987ca016a0b2c43300b5058e290805a82bb108402d4157883e016a0a9c41d00b5054620c805a829b105c02d4149882a016a0a3c41300b50506208805a827f10dc02d413d8862016a09dc33d207d024e1a58092801b1d24006412786ce049a02ac54f00a9035e2b480d6803f013c00f413581a22c8a014c02900e1033e067807082630edc165412f8afe1992090c64703b102f605e8230823b109402d410da732131c47340efa736090206fd2bd0c861c9a06ec1c101b7071400040d78d7a20da04bc0970896016a065c4651bc901c60018000809f05ec2b2800080770fdc02d4029873a1d4c790401d82e645142309146803311140a9805a8027037c02d40018076068c014839b00320b04027834502ae19bc0c080011fda007435f8071077e004c0f540718052006402785ab01ba01c4097408187c6016a00cc019003901c6038814c809f013c02bc057011100a6014803a80b7016c040810d0239016e0e681c900b502060908b2f0102048407783c52906036a040c08101de032c0e58b30819713ec077408182422cbc09080cb02622a7c06b83e101022b9c1ed8ab88263048459440cb81de520c09881c50242546c57d80cb02420eac19f85c9164d04c6077875304e212c401c81210112176457d40d781de1efc06b4121839603be02d800301dd046608c925f0e0649a208cc7090dfe4982088c587076e49ec93b90570e6a54540b486d70e8a0222086c1cd03962c5a085c5372a4904262c48542820721dc9ba40e1922e2a8206dcb1715a20ac457340d7838a032e08681cb1509026e2278120810305040e58b0880ef000c0894075a6ce41aa029c1c9038600ee01181cf007601d400e404f839e00ec044804f003a0e5c09780dd10063e340a8404f839e01dc02781d700a501de044801d025e17440a881cf007601d61cb8802807700ec0e7407187c2040a01dc755003900e63a98486805f060437382c927320382014c1c30071009605590ea804700640898019004a04f4014875b003a008c03b8041057a04a419e83a5035200142c6810901e6052c438867d0fde49ec3ef891d01ee065c0de4023814a04a409e833d06a20704043803b0482092c34880f302ca21c409887f128321e7401181170faa00bc09f4023825221c43f8879d0fde49ec12e807502d602fc0a4802301b614b410a880702960404082403b8382021c1a880a50eb607d401d80cb01e604a409e833d02ca21c409887ef00e249ec0b1403b825207b408b838703e604f419e81c1107e03cc04387ef07ba05ac93d81310292506401d821502c500ee018809b02b500a600c8025003a00a401d811280ef0704043403b807604a409e80a506a20704043833d01ae04c436f80f302e21f1c3d587e3030a14841038fdd01dd00ee09480f30296044c052808100760d449d287b700ee518a040c13d0296044c1a880a5020a04041588117274a1f0494480ef067a45ec882841722f100a600c80250252007409e8041010200a409881c1010e035c0a58109810e0af409483a501e61efc9a580e5026a163408292d502121eac3f18311062605a48564109833e0af41c283a525aa04042c287a90f5a1eac3b987e305120a341b18531093a0fd441640d7919a03943df80f280d70944092812b0b46225c152403b8562045a014c019004a04a400e84f30315009600c81c9003900660018019004a12ac35580d7025e042c09d814d0052013c01d90a08053000c06b8109005100960018119004a0f540e1810b025e000c0a694ab028e124c01dc79b24f64b540814025800604640a8804f0386042c029819f0716000ca558147072e1d541a9912b029a080412780dd09261c4c1d6401980060544012806b00321d1c01d811102160e240d74111800603740358025074a00e40978587090619c4088888106ae0e1c3f1831302320a2c420814d0d8a1afc0b74019800601ac012815d007200642b880890ed604bc201811901ba00ec1c382e482bb000c0ae81b100061dac2b4813b0ef21ae4085802502a206b40fe804e836300940d8810a82bb000c012810b071201ac0a8815d027603d402782bd035e) (q (ReplayFast.packedGroup 6 0x9c2b081912732514437386ef27364b84010803b0336057c16380510d9a16d4a9d80070a0e12c422c403b898e06549ff40278022060401383450696538c9c480130d9e1594a7185c50b124e6c01d85110286133441792bc80774b8401085650e32162403d836b0076141a013c0110b1206040cd81c5004e004c04b939b0b2e0cc437792e10042059c1778f9b06e60dd428380550fba16d401dc3f308b1009e013803b0d2606ba01dd39b0f76183419881670dce034c18240278b12009c9cd87bb0662059c95f8304804f179c289850f0dce0c1429b80de802316240c0819f0b3a066447485132a561b9c00880270bfe1a4c06f40278b120fcc0088181033223a428986ef0dce54ac0e281cb0b12067c2ce929901a6048c02894830b8a0d9c078886708e24a5c01d80e122fa009c0064011830216240cc88e90a261bbc373952b038a072c0cf859d03264a643ee83050d9e16d42f582c1199e12c41cc886708e24a5c008403b8366459a008d17d155600ec00840d3873a0142063c3450396064c19182f906ca169c19040bf8b120d140c0815f28a223a408f401583da072c9e9945d002a19c2028c75300a1027604e81a51631027655080bf01b62a1c04e8afd00022cec3df8b0b15760f6c574948327710276000809d038a2a1a04ec1a51632000459d809d166a16b428d8283167a02240a98b0a813b2a840d28b190002027405fcb3d154200b400084e11675029e36d8ac681372aec0408abe801b0034000875315b9003656e81a50136022406d80a7001a2b5c0008565159e16242ce8a97017e00b456f40bf80022a5c2d687bf15962b3495f80cf06361afc091400d959e000407a8acb001a2a5c56f809d82224aba04dc09b034a2b3a04dcadd01362b2c05f8acd013a146c56b40bf952e000445481c5014d026e19f809b159a1b7c15e8315152d026e2ec851b15ba2b7c3418ad6811f00040e68acf15a62b54227849f00d60d6c2c1808f159a2a5c1f78873077e1ecc109825720760a9433180f727ee201a047c001039a018c567406b805a0382013c005004e0044064802d06b62a2403b8a8300c62a040cc818d21c201aa031c0630275009e002802d00220d6c03b8b19150e1efc585802705d2095c3d94027800a2aea008c00501e206f400880271666023c15482371575023e0dd817d0135009e00281bd002201dc016849f011e113c0138a93164a157c4a687a116b620542b2875308d618f495e836525a1009e002802d00ee06f4008808f01f603fc013409b813606cc8ac409b892a45540a49164804f00140168077037a0044047844f0376127c1548027150612142af87a1026a2054933809a804f00140de8011005a01dc047844f0b0a018c05f8a7929a2009c54040bf876e1c4c0d081bb093e157c4a6879b0f4249ec93b88290fc2205482b813708d205a4359879505da54540ba409b8ea6501434d85e7046e03e2047cb4716362a241548abd04261efc586405980b22a02035caaf019229e201dcb3b1522032456e402d800a00b427d8000805b00b40e2803a80a315941c9403b80ee0014016858b09621d3401d86630e860a541b2805100d6520c09a808f005a162c3a6803b0cc61cf414a874306ca0014258807700a201aca4181bb093e2d1454892d50f521eb4562879d0ee6253404d80bf011203541e5889681371604080844f018d023e016858b0e9a00ec33182950e860d9400284b100ee0144035948315e501ae03b802d09621d34002849f011e01ac53e8aeb10e6157c227948d0f422bcc40a85652651023e447845d090901ae031806b0562029a035c0050aba25440df8acc80a32c649dd9483167500ee002802d0076034c04481bb02c500ee24f8005005a12c4028807701ce045c03580110b2e00ec04d808e807700b43a6858b0e860d9439e849f0376001425880e715d61614227803b15e609dc180807a822f00140169483022e2bca01dc089287200ec3af4117805a520c24f80050962039c04d8b4481cf2ccc58c8ae916164b541c4927b0fde20fa03bc1cd005901ae43980c901362b52028ca8714fa026c544402d8002001601681c90976000c0028050805b12ec016802280a3045c0ad8128805b04b402894fb0059014609284bb00061a34a688112805f48549018149240d0016002802d897601da00bc0d900a1001601684bb0376005c09586891e96001413f812d0d1e000c0ea939b00d64c549848155037100b625d81bb002e04ac3448f4b000a09fc096868d000607549cd806b04924c549848502802f076400b84bb000600b43ad812d03760572016c4bb0009005e0ec802d03764e6c25d80030966077400b814b005e039c0ed402f83764e6c20282fd005e06aa0eec4bb0045076e09281aa83b312ec029402d825a06ec9cd8697049200b425d81d7800600143ad402d83764e6c25d8003005a052c09283d100550756346812d002500160008005038f000c0e48128800b008c1e2800483830004002c1c10009070e8fb805b221505ae0b5922e829b053491841b9a25a016c920415d8372057402d922882e705cc888815d244505ce02d8147223105ae02d912282a71d2494c414182d605040a9911682d744740b592288197069c018409382e6032c00e406387120e1c0534037806e48c40b29116806f047402d9124805f222c47d40058002) (ReplayFast.packedGroup 6 0x482202ec0b7002e09f41d08b4c806f051c921401982ae05c4911400f806e003c30680190c5a000c00b805d0fa64e94128928880bb003c30680190c5a00dc02e8351014651840cd94770e1a001202ec35101dd00de9c3800e803300640cc81932085006631485e90bce003c3068003003223dc01b8087032a063c9e882fb019e1a2c2e98102806f000c31484f10bce17a4a658a13208618a40438187019e1a2c2e682a726e9006603d8036801f024400780c7003216cc821818f017e036a00cc0c700ba005c0488039003201ec03b80d101b614e4286818f060a0bc417b80e8803300e4043800f00ba0064048862307a6063422140c7801e02440c380db0a26182c05fc07b07a5003e02e8181068a003c06d405d807201740488023017e061c0af846f273101760118193012d015602e81a72535014e0489185020d005e0298017015600e40438ac48047131c06a401780a6063404880170c0e01da00bc01700a60634048800300f6475c1e9401780a6063401c8023012201549cc80cf0a261a4400b4055a9b6014c0c680390046185c0708055275e1c340c540a3838604740b2910880a7025c3488053010e024404b86910146027406386850bca00e4011803b01ba00dc31180f3033a191446380f503fe03b207ac1810dce033a079c0f1273e1b94a2c870d22dd008e01d808701ba0cdc0cc818f01ee03cc07c86910bca18ac06786d701ea0674013802326e903d606786d7066e03d401340f98332025a07bc199012e0664348803681eb0244a0540f39202411a076c83d004d0156076815100a903b68fb81472409005e30b93af0069000600b8000802b0054000400f801e0002073d2bf00010396a02800081c354ac00040db835e000206cc1a9000102a6054800081ab4ffc00040d3a7fa0002068c10b000100e601c8000819f042400040cd92960002063c1910001030e1bc8000817f0f7c00040bd89c20002059d5290001028e1f980008133520c00040918b120002045c5610001021e0e5800080fb1d4c000407b8e9a000203cc4b1000101de2ce800080eb166c00040718b320002036c597000101762b1800080ab04748fa400b8002166c00540418c1a03f2017c06d26a5004e223801280470f0c04540018046071c0004023805e0f1403880e50382008a017c3c50e6200bc038802300820d2c08940418002015403880d100820394011838901e604141f0833f0262052a02ac071000203440118055019a0ac40b0814a80ab01c400080d101ca008c079810500ea0f840a540538c5600da017c0dd010d005e2b286fa802b133c054400f8b12000c0c086270c562404348868b001e144ca6c83310a2225d426681e90ce5003e345869100060604480862b0c4e07143a986e7060a017402580150152151c267863b0fa20a3c1bb837106d209640cd845302ce003a00ac6910d16012c0dd862b039607143a98401270e066c2cc814f24da15240bb827f001a4cd4071847f23c248ec8b48cc52251004631386910d16012c05e4007a3fe48440ac9196800b00440b540038006001400380770029001e002859b000500160018005002e000400383de802f001c1fd8181000200bc0cc80c711d2144c377801680a3493c0ab925e802f005c99a924f028e4902017c02f0006001c02881b525c21bbc08c4051a5c60572017c00301ba001c0c0802f032a059c196800b022a033c0ae939b0d1a00ae0158af2805f000c0038181023e066c1a5800b0d26501406181b8802f048ca02400b836e04fc02d9238800706040058003021206bc8c28036800700ec0059299000e03740e7800300a200bc0cc8193014a005c0cc832305f20e6424882a30d4501460058051033200da028c4c7000e060401788e903261344a28402f801600da00ac1d70001002e0058015005e05ca01dc1cd00a500be005801502ca054408e910e802b0054029801500161c94038875a802b060400580072a56072c063818b0ea64cd2005c18100160664474400b812e03740c0939b00160cc41a5834929b2050c11480070d161eec306862d0d2223ec03c83950e5e11cc3ad81cb01da240c9ba400ba7361bbc17e92e100161bb400a81cd0396037436b94f9005e0cdc013402fa9f202cc4864027952a065c53c400b8dde4b8417e86ed0dae4e6c005801581ba014c3ad8003039d002e0e2868b000e06043a982a907be002c0e681cb038a18a49ba8a950ba6059c0cd8337014500460b2811d2229002e3a981cd030218b41a582ad033600540b340078302001c00585890b3600443a280bf28a21b9c8c280970ea64252008c00700161d4c008801982de2d32008c1cb0017001c000800300221b3c2d5800a8023000c2fb800b83921d6a003c00700220d141a4800b00220d2c0cc8345000e4a64001817905c2001435080270bda188400c91bf0b6e0b241df939b00f9004600880070002000c36793af03020014017885d066202449cd8141029900be0d683050bd61a8a008c00700224e6c000818128a214d428986e7098e0724017815f09d100be0019095005e004c05280d88023001c0c082c706621b9c377801128a214d41c992990002001401382c1069a4dc428c85ec804f425404c86a28023060419886ef0dce54ec163800711d2066c0af84e500221c6402a85068023425498482470225001e0c085890022))) (q (ReplayFast.packedGroup 6 0x6ec0324007800a00ec0dd8099001a02f40018057013a03c40038f2d06b203247968005037601f406880bd009e00ec00180b301aa035c2dc8193030e538404b84430bfa18ac9ef807f02460cc400c801c800f001401d81bb000204bc04c800d017a000c02b809d000e146c545400789261e6c93b94990029001604380090007005c001800700160012001c007000a005c34b815d002e001434b86930006039c043868d008251249cd86970055000e002806d0076005c043869701ba01e4971802128c21a4c00880030122059c0cd83550c520c9c00780130e4e037c95e85c50d5e0dac8b540138d9e06e2007c6930d2e1ae40729334800b004400b80870072004c003803b001e1b3c99a80048027001c04b40118046057c04584c709ce005c00180910022043423786ad0c161c2c37940118116131c2738023002e000c04880130036001c38c870b002215440c388ef29b1004e01180e10312004a00dc02302be022c26384e705c2005c001809123ae4b840088097004205fc462807900de4dcc3be85068033203455b4017802e021c31581bb00722b1200bc0070376025a00ac51b169d0046008813f00b641d2008cf2902e23c72004c1630111001e018818d0332064c04384f30012001c00184f1002200548c791b123ce005c18791852401005e03393db238207440998073015a01248a2803326921e543cc86b30f8a02c48bc810f0fd20a1c8fe86010421005601d81930062008c003800302de0062008c087001201cc0188007015a01240c98171002a005c03a91a5000e064c01880030022008c01d84db0033340c19e8cf8802f008c00b8477013500569c38008802300249c3800702e204740c9819909e6033400a4007801201cc018818d0332064c06e808709e610f4050843b002e006400380112322464c8ca8461005a45c400d801f02da1a7404e918d018a1f0c05a402d805e006e85a809c800f0064004843b002e10f40cc8087000e45e401790b501260272003c0190332002421e91f90876005c0c9918f031a46c40999051034602841ff803101ba021c04884f300c2006c38487032406001c90080710a0a141c01682ff030610e41478795015e015405c86b3012622fa016c07b22e5006e8c7802309e600f402191452382007c13980d923f21c24381800724024dac09393788033002421d81a3014210f41ff8073006206340c9808709e60064016870f20ee46d4099803523d2074c181806726921e543868707247248d491b80710a0a141c05d917f00361acc01e804322a2473405c885b26d5006e03880170142064c06e8087015e02c414791510306506400d801f22e622c402f403589e6064c0c68009087a10ec00b8019005a00c40d1870f236a04cc1ff807304660bfc0c1828f015e00d48bf843900c21e543869235045e47340e880430d6500d621d843d0ec21a72016c70f23350066004819300461c3c00c401f81d603c405c80d2803313cc0c68031087a028421d80170022064c8ce919f08c200648c5904b008e20143b780828033064c279818d006210f4050843b002e004438691a1034617bc9b5885b1f7e0ffc3868707234a46848d180710fba141c22b801e8023136c0ac8045028a20cc95d878d030a173c2f185db2372012c8ef4009806206340c984f300320284008844100ea00b401a803709b60564022814510664aec3c681850b9e178c00491b723a2012e02593a88013011426d814510664aec0c285e30b9e167c41893170f1a05640bd800900d247548d7804b859e080a01bc70f234900d600c8011088201d491c870f005b0064008844100ea06640c984f3002b48548cc8159240500460c6801500320a3c054854b0a8e14dc28980910c1610fc00880768033063401880870006006405485370122144c01a80770c160f4c0168a94806b144c3058091017d006601a8075006e04f400c4037806e054408e9224806f00dc9154035811a051c0b8924a806300c403c8017006202ac0c680910f86014c287403180ba01d40558003012a027c0c68091006a18a431286930d1a4b8400a83d30062012c463403580b201740368075032602ac0118003012a06340cc80dd010e014438c809901e202dc035804d00c64b84a718034809b0264048851307a6439c30c804d0e4d01460c980ab00460164367805d00ea000c0c68199010e00d40378063266a0142031c06d0156025404f80630102032c28340818a8e014a031c4cf00a5016602e8075032602ac011818d03320374051805901ce020403192030e1e48e2031c07500c6119c05b87d50109023691481572471018e92d8171247d0166051805d00ea064c055809f0046000c04a818d0332037401d80870d26023407880a5005a02dc1ad8059011e03245418063151102de8a5870f22cd02960b781388147021c04e408d8ca208b40f68399011a34fc179811b11c1020611e82f9060a030202ec1930156066406e803b010e027402e8039013a008c001811d01021b3c99a80a323fd020600b800f0faa03c4040405d8326008c0558003033200ec043805d23ee028e0b78b0f067a2c72040c11d027a48cc232915080bb029406e80ab01022a2c22d801700ba03c456b80e3019212440d8405d814a02ac0018b0f01ba005c051827f00ba498a051c239047a07b458080a30672069458e40a382e2) (q (ReplayFast.packedGroup 1 0x6043800503760094562800300ae00140dd803b00fa026400080bd025e001c0618653007e00a4a7e812129c64b2400480a715660cfc0134009800a) (ReplayFast.packedGroup 0 0x400180870111)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39152 : (runProg 6 (evenMask 217) (s39152,get4 s39152 0) p39152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [60] 0 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h62 h64 h76 h79 h80 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s39152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z6358,(R u1 Z3 1)⟩,⟨Z932,Z4527,(R Z7695 u98 98),Z932⟩,⟨Z1800,(R Z5167 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z5589,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z139,Z3883,(R Z6556 u98 98),Z139⟩,⟨(R Z1145 u88 88),(R Z4756 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1980,(R Z5258 u79 79),Z1980,Z1980⟩,⟨Z2831,Z5711,Z2831,Z2831⟩⟩,⟨⟨Z320,Z4146,Z6720,Z320⟩,⟨Z1363,(R Z4831 u8 8),Z1363,Z1363⟩,⟨Z2205,(R Z5362 u20 20),Z2205,Z2205⟩,⟨(R u60 Z3056 60),Z5935,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4308 u20 20) u62 62),Z7147,(R u76 Z548 76)⟩,⟨(R u93 Z1498 93),(R Z5083 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R Z5479 u62 62),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,Z6120,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3688,Z6392,(R u65 Z24 65)⟩,⟨Z980,Z4567,(R Z7732 u64 64),Z980⟩,⟨(R u44 Z1827 44),(R (R Z5196 u20 20) u79 79),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5611,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z182 76),(R Z3992 u8 8),Z6590,(R u76 Z182 76)⟩,⟨Z1193,(R (R Z4775 u8 8) u79 79),Z1193,Z1193⟩,⟨Z2031,(R Z5280 u79 79),Z2031,Z2031⟩,⟨(R u120 (R Z2891 u88 88) 120),Z5733,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4183 u62 62),Z6858,(R u80 Z384 80)⟩,⟨Z1395,(R Z4854 u8 8),Z1395,Z1395⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z5392 u20 20) u103 103),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3195,Z5994,Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4348,Z7280,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z5104,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z5512,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3455,Z6164,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z6436,(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),(R Z4615 u62 62),(R (R Z7767 u64 64) u98 98),(R Z1036 u88 88)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5216 u79 79),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u120 Z2762 120),(R Z5636 u62 62),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z255,(R Z4014 u8 8),Z6654,Z255⟩,⟨(R u93 Z1281 93),(R (R Z4793 u8 8) u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R (R Z5312 u62 62) u79 79),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R (R Z5766 u62 62) u103 103),Z2982,Z2982⟩⟩,⟨⟨Z465,(R Z4220 u79 79),Z6966,Z465⟩,⟨Z1440,(R (R Z4877 u8 8) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z5426,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,Z6030,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4414 u62 62),(R Z7512 u98 98),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5125 u62 62),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z5535,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,Z6214,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,Z6518,(R u1 Z99 1)⟩,⟨(R u24 Z1098 24),Z4675,(R Z7842 u64 64),(R u24 Z1098 24)⟩,⟨Z1936,(R Z5237 u79 79),Z1936,Z1936⟩,⟨Z2785,Z5667,Z2785,Z2785⟩⟩,⟨⟨Z289,(R Z4046 u8 8),Z6682,Z289⟩,⟨Z1330,(R Z4813 u8 8),Z1330,Z1330⟩,⟨Z2156,(R Z5334 u20 20),Z2156,Z2156⟩,⟨Z3018,Z5810,Z3018,Z3018⟩⟩,⟨⟨Z502,(R Z4254 u20 20),Z7011,Z502⟩,⟨(R u29 Z1477 29),(R Z5059 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),(R Z5456 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,Z6080,Z3319,Z3319⟩⟩,⟨⟨Z883,Z4476,Z7558,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5557 u62 62),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3574,Z6258,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z6366,(R u1 Z9 1)⟩,⟨(R Z957 u20 20),Z4535,Z7706,(R Z957 u20 20)⟩,⟨(R Z1814 u103 103),Z5173,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z5593,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z3978 u8 8),(R Z6564 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1149 24),(R (R Z4760 u8 8) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1987,(R Z5262 u79 79),Z1987,Z1987⟩,⟨(R u120 Z2869 120),(R Z5717 u103 103),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z325 u8 8),Z4155,(R Z6829 u98 98),(R Z325 u8 8)⟩,⟨Z1374,(R Z4839 u8 8),Z1374,Z1374⟩,⟨Z2233,(R (R Z5374 u20 20) u103 103),Z2233,Z2233⟩,⟨(R u60 (R u44 Z3066 44) 60),Z5958,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4316,Z7207,(R u76 Z593 76)⟩,⟨(R u29 Z1503 29),Z5089,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R Z5483 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,Z6134,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,Z6408,(R u65 Z28 65)⟩,⟨Z986,(R Z4584 u62 62),(R (R Z7740 u64 64) u98 98),Z986⟩,⟨Z1831,(R (R Z5201 u20 20) u79 79),Z1831,Z1831⟩,⟨(R u120 Z2667 120),Z5618,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z186,(R Z3998 u8 8),(R Z6598 u64 64),Z186⟩,⟨(R Z1197 u88 88),(R (R Z4779 u8 8) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5286 u79 79) u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u49 Z2907 49),(R Z5741 u62 62),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z392,(R (R Z4190 u20 20) u79 79),Z6875,Z392⟩,⟨Z1406,(R (R Z4860 u8 8) u103 103),Z1406,Z1406⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z5402 u20 20),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3206,Z6006,Z3206,Z3206⟩⟩,⟨⟨Z671,(R Z4362 u62 62),(R Z7291 u64 64),Z671⟩,⟨(R u29 Z1556 29),Z5108,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2495 49),Z5516,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,Z6178,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z6444,(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),(R (R Z4643 u62 62) u103 103),(R Z7775 u64 64),(R Z1040 u88 88)⟩,⟨(R Z1869 u108 108),(R Z5222 u79 79),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2769,Z5646,Z2769,Z2769⟩⟩,⟨⟨Z267,(R (R Z4020 u8 8) u103 103),Z6662,Z267⟩,⟨(R u93 Z1293 93),(R Z4799 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R Z5317 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R Z5777 u62 62),Z2992,Z2992⟩⟩,⟨⟨(R Z480 u12 12),(R Z4227 u79 79),Z6987,(R Z480 u12 12)⟩,⟨(R u76 Z1445 76),(R Z4883 u8 8),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2323 109),Z5434,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3293,Z6040,Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4424,Z7520,(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5130 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z5541,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,Z6222,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R Z6530 u64 64),(R u1 Z103 1)⟩,⟨(R u24 Z1111 24),(R Z4688 u62 62),(R Z7852 u64 64),(R u24 Z1111 24)⟩,⟨Z1946,(R Z5241 u79 79),Z1946,Z1946⟩,⟨Z2807,Z5675,Z2807,Z2807⟩⟩,⟨⟨Z293,(R Z4123 u79 79),(R Z6688 u64 64),Z293⟩,⟨Z1347,(R Z4817 u8 8),Z1347,Z1347⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5342 u20 20),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3042,(R Z5822 u103 103),Z3042,Z3042⟩⟩,⟨⟨Z512,(R Z4260 u20 20),Z7028,Z512⟩,⟨(R u93 Z1486 93),(R Z5063 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z5462 u62 62),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,Z6088,Z3325,Z3325⟩⟩,⟨⟨(R Z907 u20 20),Z4491,(R Z7591 u98 98),(R Z907 u20 20)⟩,⟨Z1730,Z5151,Z1730,Z1730⟩,⟨(R u113 Z2552 113),(R (R Z5564 u62 62) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,Z6270,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,Z6371,(R u1 Z15 1)⟩,⟨Z962,Z4551,Z7720,Z962⟩,⟨Z1819,(R Z5181 u62 62),Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z5599,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z3983 u8 8) u79 79),Z6570,(R u76 Z172 76)⟩,⟨(R u24 Z1158 24),(R (R Z4766 u8 8) u62 62),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1994,(R Z5268 u79 79),Z1994,Z1994⟩,⟨(R u120 Z2877 120),(R Z5723 u62 62),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4163,(R Z6840 u98 98),(R (R Z348 u79 79) u103 103)⟩,⟨Z1381,(R Z4843 u8 8),Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R (R Z5380 u20 20) u62 62),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z5974,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4330,Z7240,(R u76 Z599 76)⟩,⟨(R u93 Z1527 93),(R Z5094 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5492 u62 62),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3418,Z6148,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z6416,(R u65 Z34 65)⟩,⟨Z1019,(R Z4590 u103 103),(R (R Z7747 u64 64) u98 98),Z1019⟩,⟨(R u44 Z1835 44),(R Z5208 u79 79),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),Z5624,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4004 u8 8),Z6610,(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),(R (R Z4785 u8 8) u20 20),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u120 Z2070 120),(R Z5292 u79 79),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2928 113),(R Z5752 u62 62),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R Z4206 u79 79),Z6892,Z406⟩,⟨Z1410,(R Z4867 u8 8),Z1410,Z1410⟩,⟨(R u45 Z2309 45),(R (R Z5410 u20 20) u62 62),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3211,Z6014,Z3211,Z3211⟩⟩,⟨⟨Z696,Z4384,(R Z7343 u98 98),Z696⟩,⟨(R u29 Z1566 29),Z5114,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R Z5524 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,(R Z6194 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R Z6496 u98 98),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4654,Z7805,(R u93 Z1070 93)⟩,⟨(R u45 Z1886 45),(R (R Z5227 u79 79) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2773 120),(R Z5655 u103 103),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z277,(R Z4026 u8 8),Z6668,Z277⟩,⟨Z1309,(R Z4803 u8 8),Z1309,Z1309⟩,⟨(R u109 Z2128 109),(R Z5321 u20 20),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2996 u124 124),(R Z5789 u103 103),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4234 u79 79),(R Z6995 u98 98),(R u76 Z489 76)⟩,⟨(R u76 Z1453 76),(R Z4889 u8 8),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2328 109),(R Z5441 u62 62),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3300,Z6052,Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4442,Z7533,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1651 80),(R Z5136 u62 62),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2523 49),Z5545,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,(R Z6230 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R Z6538 u98 98),(R u65 Z117 65)⟩,⟨Z1128,(R Z4730 u62 62),Z1128,Z1128⟩,⟨Z1966,(R Z5248 u79 79),Z1966,Z1966⟩,⟨(R Z2811 u56 56),(R Z5691 u62 62),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z297,Z4132,Z6696,Z297⟩,⟨Z1353,(R Z4821 u8 8),Z1353,Z1353⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5347 u20 20),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3046 u124 124),(R Z5841 u62 62),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z531,(R Z4274 u20 20),Z7042,Z531⟩,⟨(R u93 Z1490 93),(R Z5067 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z5466,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z6096,Z3333,Z3333⟩⟩,⟨⟨Z922,Z4495,(R Z7629 u64 64),Z922⟩,⟨Z1736,(R Z5157 u103 103),Z1736,Z1736⟩,⟨(R Z2574 u98 98),Z5571,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3615,Z6278,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,Z6382,(R u65 Z20 65)⟩,⟨Z970,(R Z4558 u103 103),Z7725,Z970⟩,⟨(R u44 Z1823 44),(R Z5192 u62 62),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),(R Z5606 u62 62),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z3987 u8 8) u20 20),Z6582,(R u76 Z178 76)⟩,⟨Z1186,(R (R Z4770 u8 8) u79 79),Z1186,Z1186⟩,⟨Z1999,(R (R Z5275 u62 62) u79 79),Z1999,Z1999⟩,⟨(R u120 Z2887 120),(R Z5727 u103 103),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4168,Z6848,(R (R Z352 u79 79) u103 103)⟩,⟨Z1385,(R Z4850 u8 8),Z1385,Z1385⟩,⟨(R u44 Z2244 44),(R Z5384 u20 20),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z5986,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4336,(R Z7247 u64 64),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5100 u62 62),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2477 80),(R Z5501 u62 62),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3428,Z6156,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,Z6428,(R u1 Z38 1)⟩,⟨Z1029,Z4603,(R (R Z7758 u64 64) u98 98),Z1029⟩,⟨Z1850,(R Z5212 u79 79),Z1850,Z1850⟩,⟨(R u113 Z2726 113),(R (R Z5630 u62 62) u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4010 u8 8),Z6620,(R u65 Z227 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R Z4789 u8 8) u20 20),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u120 Z2075 120),(R Z5298 u79 79),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2946,(R Z5759 u62 62),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R Z4212 u79 79),Z6948,(R u65 Z434 65)⟩,⟨Z1414,(R Z4871 u8 8),Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z5420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,Z6022,Z3237,Z3237⟩⟩,⟨⟨Z722,(R Z4392 u103 103),Z7383,Z722⟩,⟨(R u93 Z1580 93),(R Z5119 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z5530 u62 62),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,Z6202,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,Z6504,(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R Z4667 u62 62),Z7835,(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),(R (R Z5233 u62 62) u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R Z5661 u62 62),Z2777,Z2777⟩⟩,⟨⟨Z285,(R Z4032 u8 8),Z6676,Z285⟩,⟨Z1323,(R Z4807 u8 8),Z1323,Z1323⟩,⟨(R u44 Z2150 44),(R Z5330 u20 20),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 Z3000 60),Z5801,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4248 u62 62) u79 79),Z7003,(R u76 Z498 76)⟩,⟨(R u29 Z1471 29),(R Z4897 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),Z5449,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3310 120),Z6066,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4462 u62 62),Z7543,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5141,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5551 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3564,Z6244,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R Z6550 u98 98),(R u65 Z127 65)⟩,⟨Z1141,(R (R Z4752 u8 8) u20 20),Z1141,Z1141⟩,⟨Z1974,(R Z5252 u79 79),Z1974,Z1974⟩,⟨(R u120 Z2818 120),Z5701,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z314,Z4140,(R Z6706 u64 64),Z314⟩,⟨Z1357,(R Z4827 u8 8),Z1357,Z1357⟩,⟨(R u44 Z2197 44),(R Z5356 u20 20),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3050 u124 124),(R Z5855 u62 62),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4284 u20 20) u103 103),(R Z7118 u98 98),(R u76 Z541 76)⟩,⟨(R u93 Z1494 93),(R Z5073 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z5473 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z6106,Z3352,Z3352⟩⟩,⟨⟨Z927,Z4514,(R Z7691 u98 98),Z927⟩,⟨Z1787,(R Z5163 u62 62),Z1787,Z1787⟩,⟨(R u49 Z2578 49),(R Z5579 u62 62),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3620,Z6288,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,Z6360,(R u1 Z5 1)⟩,⟨Z933,Z4531,(R (R Z7696 u64 64) u98 98),Z933⟩,⟨Z1811,(R (R Z5170 u62 62) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2589 49),(R Z5590 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z141,Z3884,(R Z6558 u98 98),Z141⟩,⟨Z1146,(R Z4757 u8 8),Z1146,Z1146⟩,⟨Z1982,(R Z5259 u79 79),Z1982,Z1982⟩,⟨(R Z2839 u103 103),Z5712,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z321 u8 8),Z4147,(R Z6730 u64 64),(R Z321 u8 8)⟩,⟨Z1368,(R Z4832 u8 8),Z1368,Z1368⟩,⟨Z2209,(R Z5366 u20 20),Z2209,Z2209⟩,⟨(R u60 (R u44 Z3060 44) 60),Z5939,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z554,(R Z4310 u20 20),(R Z7162 u64 64),Z554⟩,⟨(R u93 Z1499 93),(R (R Z5086 u20 20) u62 62),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2396 45),Z5480,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3375,Z6126,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,Z6396,(R u65 Z25 65)⟩,⟨Z983,Z4568,(R Z7733 u98 98),Z983⟩,⟨Z1828,(R (R Z5197 u20 20) u79 79),Z1828,Z1828⟩,⟨(R u120 Z2660 120),(R Z5615 u62 62),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z183,(R Z3994 u8 8),Z6592,Z183⟩,⟨Z1194,(R (R (R Z4776 u8 8) u79 79) u103 103),Z1194,Z1194⟩,⟨Z2032,(R (R Z5283 u62 62) u79 79),Z2032,Z2032⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z5736 u62 62),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z386,(R Z4184 u62 62),Z6860,Z386⟩,⟨Z1396,(R (R Z4857 u8 8) u62 62),Z1396,Z1396⟩,⟨(R u44 Z2253 44),(R Z5397 u20 20),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3196,Z5996,Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4349,Z7281,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5105,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),(R Z5513 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3456,(R Z6166 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,Z6438,(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),Z4619,Z7770,(R Z1037 u88 88)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5217 u79 79),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u120 Z2763 120),Z5637,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z256,(R Z4015 u8 8),Z6656,Z256⟩,⟨(R u93 Z1286 93),(R (R Z4794 u8 8) u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),(R Z5313 u20 20),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2989,(R Z5767 u103 103),Z2989,Z2989⟩⟩,⟨⟨Z466,(R (R Z4223 u79 79) u103 103),(R Z6970 u64 64),Z466⟩,⟨Z1441,(R (R Z4878 u8 8) u103 103),Z1441,Z1441⟩,⟨(R u109 Z2320 109),(R Z5429 u62 62),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,Z6034,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4415 u62 62),Z7514,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1594 93),Z5126,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z5536,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3503,Z6216,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,Z6520,(R u1 Z100 1)⟩,⟨(R u24 Z1099 24),Z4676,Z7844,(R u24 Z1099 24)⟩,⟨Z1937,(R Z5238 u79 79),Z1937,Z1937⟩,⟨Z2787,(R Z5670 u62 62),Z2787,Z2787⟩⟩,⟨⟨Z290,(R Z4047 u8 8),Z6683,Z290⟩,⟨Z1335,(R Z4814 u8 8),Z1335,Z1335⟩,⟨Z2161,(R Z5335 u20 20),Z2161,Z2161⟩,⟨Z3037,(R Z5817 u103 103),Z3037,Z3037⟩⟩,⟨⟨Z504,(R Z4255 u20 20),(R Z7015 u64 64),Z504⟩,⟨(R u29 Z1483 29),(R Z5060 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),Z5457,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,Z6082,Z3320,Z3320⟩⟩,⟨⟨(R Z904 u20 20),Z4480,Z7559,(R Z904 u20 20)⟩,⟨Z1723,Z5148,Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R Z5559 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,Z6260,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,Z6368,(R u1 Z11 1)⟩,⟨(R Z958 u20 20),(R Z4546 u62 62),Z7707,(R Z958 u20 20)⟩,⟨Z1815,(R Z5176 u62 62),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z5596 u62 62),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z3979 u8 8),(R (R Z6566 u64 64) u98 98),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1154 24),(R Z4761 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1989,(R Z5263 u79 79),Z1989,Z1989⟩,⟨(R u120 Z2871 120),Z5718,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z329,Z4156,Z6831,Z329⟩,⟨Z1376,(R Z4840 u8 8),Z1376,Z1376⟩,⟨Z2235,(R Z5375 u20 20),Z2235,Z2235⟩,⟨(R u60 Z3067 60),Z5962,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z594 76),Z4318,Z7209,(R u76 Z594 76)⟩,⟨(R u29 Z1505 29),Z5090,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R (R Z5486 u62 62) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3412,Z6136,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R Z6410 u98 98),(R u65 Z29 65)⟩,⟨Z988,Z4586,(R Z7742 u98 98),Z988⟩,⟨(R u44 Z1832 44),(R (R Z5202 u20 20) u79 79),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2673 120),Z5619,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u76 Z187 76),(R Z3999 u8 8),(R Z6600 u64 64),(R u76 Z187 76)⟩,⟨(R Z1198 u88 88),(R (R (R Z4782 u8 8) u62 62) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2067,(R (R Z5287 u79 79) u103 103),Z2067,Z2067⟩,⟨Z2916,Z5742,Z2916,Z2916⟩⟩,⟨⟨(R u80 Z394 80),(R Z4194 u79 79),Z6876,(R u80 Z394 80)⟩,⟨Z1407,(R Z4861 u8 8),Z1407,Z1407⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5403 u20 20),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3207,Z6008,Z3207,Z3207⟩⟩,⟨⟨(R Z692 u16 16),(R Z4364 u62 62),Z7309,(R Z692 u16 16)⟩,⟨(R u29 Z1557 29),Z5109,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),(R Z5519 u62 62),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3463,Z6180,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z6446 u64 64),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),(R (R Z4644 u62 62) u103 103),(R Z7786 u64 64),(R Z1041 u88 88)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5224 u79 79),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2770,(R Z5652 u62 62),Z2770,Z2770⟩⟩,⟨⟨(R Z270 u8 8),(R Z4022 u8 8),Z6663,(R Z270 u8 8)⟩,⟨(R u93 Z1299 93),(R Z4800 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R Z5318 u20 20),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2993 u124 124),(R Z5781 u62 62),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4230 u79 79),(R Z6991 u64 64),(R Z483 u12 12)⟩,⟨(R u76 Z1447 76),(R Z4884 u8 8),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2324 109),(R Z5435 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3294,Z6046,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4426,(R Z7523 u98 98),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1638 80),Z5131,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2519 113),Z5542,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,Z6224,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R Z6532 u64 64),(R u1 Z104 1)⟩,⟨Z1114,(R Z4702 u62 62),Z1114,Z1114⟩,⟨Z1948,(R Z5242 u79 79),Z1948,Z1948⟩,⟨(R Z2808 u56 56),(R Z5678 u62 62),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z294,(R Z4124 u79 79),Z6690,Z294⟩,⟨Z1348,(R (R Z4818 u8 8) u103 103),Z1348,Z1348⟩,⟨(R Z2185 u108 108),(R Z5343 u20 20),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3043,(R (R Z5830 u62 62) u103 103),Z3043,Z3043⟩⟩,⟨⟨Z524,(R Z4266 u20 20),Z7029,Z524⟩,⟨(R u93 Z1487 93),(R Z5064 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z5463,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3326,Z6090,Z3326,Z3326⟩⟩,⟨⟨Z908,Z4492,Z7607,Z908⟩,⟨Z1733,Z5152,Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z5566,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,Z6272,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,Z6372,(R u1 Z16 1)⟩,⟨Z967,Z4553,Z7721,Z967⟩,⟨(R u44 Z1820 44),Z5182,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),(R Z5600 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z174,(R (R Z3984 u8 8) u79 79),Z6572,Z174⟩,⟨Z1161,(R Z4767 u8 8),Z1161,Z1161⟩,⟨Z1995,(R (R Z5269 u79 79) u103 103),Z1995,Z1995⟩,⟨(R u120 Z2878 120),Z5724,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4164,(R Z6842 u98 98),(R Z349 u103 103)⟩,⟨Z1382,(R Z4844 u8 8),Z1382,Z1382⟩,⟨(R Z2239 u108 108),(R Z5381 u20 20),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5976,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4331,Z7242,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1528 93),Z5095,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2470 80),Z5493,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3422,Z6150,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z6418,Z35⟩,⟨Z1023,(R Z4592 u103 103),(R Z7754 u98 98),Z1023⟩,⟨(R u44 Z1836 44),(R Z5209 u79 79),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),(R Z5625 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4006 u8 8),Z6612,(R u1 Z206 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R Z4786 u8 8) u20 20),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u120 Z2072 120),(R Z5293 u79 79),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2933 113),(R Z5753 u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4207 u79 79),Z6896,(R u1 Z408 1)⟩,⟨Z1411,(R (R Z4868 u8 8) u103 103),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R Z5411 u20 20),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3233 u64 64),Z6016,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4386,Z7350,(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),Z5115,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z5525,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R Z6196 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,Z6498,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z4655,(R Z7807 u64 64),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z5228 u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2774 120),Z5656,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z281,(R Z4027 u8 8),(R Z6670 u64 64),Z281⟩,⟨Z1310,(R Z4804 u8 8),Z1310,Z1310⟩,⟨Z2136,(R Z5322 u20 20),Z2136,Z2136⟩,⟨Z2997,(R Z5791 u103 103),Z2997,Z2997⟩⟩,⟨⟨Z495,(R Z4235 u79 79),(R Z6996 u98 98),Z495⟩,⟨(R u76 Z1456 76),(R (R Z4892 u8 8) u62 62),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2329,Z5442,Z2329,Z2329⟩,⟨(R u120 Z3304 120),Z6058,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4447,Z7540,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z5138,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z5546,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3550,(R Z6232 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z6540 u98 98),(R u65 Z118 65)⟩,⟨Z1138,(R Z4731 u62 62),Z1138,Z1138⟩,⟨(R Z1971 u98 98),(R Z5249 u79 79),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2812 u56 56),Z5692,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z298,Z4134,(R Z6698 u64 64),Z298⟩,⟨Z1354,(R (R Z4824 u8 8) u62 62),Z1354,Z1354⟩,⟨Z2189,(R (R Z5350 u20 20) u62 62),Z2189,Z2189⟩,⟨(R Z3047 u124 124),(R Z5845 u62 62),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4276 u20 20),Z7082,(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5068 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z5467,Z2382,Z2382⟩,⟨Z3335,(R Z6098 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z923,(R Z4507 u62 62),(R Z7631 u64 64),Z923⟩,⟨Z1737,Z5158,Z1737,Z1737⟩,⟨Z2575,Z5572,Z2575,Z2575⟩,⟨Z3616,Z6280,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z6384,(R u65 Z21 65)⟩,⟨Z971,(R Z4560 u103 103),Z7727,Z971⟩,⟨Z1824,(R (R Z5193 u20 20) u79 79),Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z5608,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z179,(R (R Z3988 u8 8) u20 20),Z6584,Z179⟩,⟨Z1190,(R (R Z4771 u8 8) u79 79),Z1190,Z1190⟩,⟨Z2001,(R Z5276 u79 79),Z2001,Z2001⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z5730 u62 62) u103 103),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z380,Z4170,Z6850,Z380⟩,⟨Z1388,(R (R Z4851 u8 8) u103 103),Z1388,Z1388⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z5385 u20 20),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z5988,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4338 u103 103),(R Z7251 u98 98),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1532 93),Z5101,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2481 80),Z5502,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3451,Z6158,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,Z6430,(R u1 Z39 1)⟩,⟨Z1030,Z4604,(R Z7760 u98 98),Z1030⟩,⟨Z1851,(R Z5213 u79 79),Z1851,Z1851⟩,⟨Z2731,(R Z5631 u103 103),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),(R Z4011 u8 8),Z6624,(R u65 Z233 65)⟩,⟨Z1254,(R (R Z4790 u8 8) u20 20),Z1254,Z1254⟩,⟨(R u120 Z2076 120),(R (R Z5301 u62 62) u79 79),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u60 Z2962 60),Z5760,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4215 u79 79),Z6956,(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),(R (R Z4874 u8 8) u62 62),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2316 109),Z5422,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3242,Z6024,Z3242,Z3242⟩⟩,⟨⟨(R Z747 u16 16),Z4395,Z7390,(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),Z5120,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z5532,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,Z6204,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z6512,(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),(R Z4668 u62 62),(R Z7836 u64 64),(R u93 Z1088 93)⟩,⟨Z1924,(R Z5234 u79 79),Z1924,Z1924⟩,⟨Z2778,Z5662,Z2778,Z2778⟩⟩,⟨⟨Z286,(R (R Z4042 u8 8) u62 62),Z6678,Z286⟩,⟨Z1327,(R Z4808 u8 8),Z1327,Z1327⟩,⟨(R u44 Z2151 44),(R Z5331 u20 20),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 Z3005 60),Z5802,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4250 u79 79),Z7004,(R u76 Z499 76)⟩,⟨(R u29 Z1472 29),(R (R Z4903 u8 8) u62 62),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2334 45),(R Z5452 u62 62),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3313 u124 124),Z6068,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4463 u62 62),Z7544,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5142,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z5552,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,Z6252,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R Z6552 u98 98),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R Z4753 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1975 u98 98),(R Z5253 u79 79),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 Z2820 120),Z5708,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z315,Z4142,(R Z6708 u64 64),Z315⟩,⟨Z1358,(R Z4828 u8 8),Z1358,Z1358⟩,⟨(R u44 Z2198 44),(R Z5357 u20 20),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3051,Z5856,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z542 76),(R Z4288 u20 20),Z7119,(R u76 Z542 76)⟩,⟨(R u93 Z1495 93),(R Z5075 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z5474,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,Z6108,Z3353,Z3353⟩⟩,⟨⟨Z928,Z4516,(R Z7692 u98 98),Z928⟩,⟨Z1788,Z5164,Z1788,Z1788⟩,⟨(R u49 Z2579 49),Z5580,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3632,(R Z6292 u64 64),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R Z6362 u98 98),(R u1 Z7 1)⟩,⟨Z934,Z4533,Z7697,Z934⟩,⟨(R Z1812 u103 103),(R Z5171 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z5591,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3885,(R Z6560 u98 98),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1147 u88 88),(R Z4758 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1983,(R (R Z5260 u79 79) u103 103),Z1983,Z1983⟩,⟨(R u120 Z2867 120),(R Z5715 u62 62),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4151,Z6737,(R Z323 u8 8)⟩,⟨Z1369,(R Z4833 u8 8),Z1369,Z1369⟩,⟨Z2229,(R Z5368 u20 20),Z2229,Z2229⟩,⟨(R u60 Z3061 60),Z5954,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4312 u20 20),Z7165,(R Z564 u79 79)⟩,⟨(R u29 Z1501 29),(R Z5087 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z5481 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3382,Z6128,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R Z6398 u64 64),(R u65 Z26 65)⟩,⟨Z984,Z4571,(R Z7735 u98 98),Z984⟩,⟨(R u44 Z1829 44),(R (R Z5198 u20 20) u79 79),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2661 120),Z5616,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z184 76),(R Z3995 u8 8),Z6594,(R u76 Z184 76)⟩,⟨(R Z1195 u88 88),(R (R Z4777 u8 8) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2035,(R Z5284 u79 79),Z2035,Z2035⟩,⟨Z2893,Z5737,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z388 80),Z4186,(R Z6862 u64 64),(R u80 Z388 80)⟩,⟨Z1401,(R Z4858 u8 8),Z1401,Z1401⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z5398 u20 20),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3197,Z5998,Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4351,(R Z7282 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5106,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),Z5514,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3458,(R Z6168 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z6440,(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R Z4628 u103 103),Z7771,(R Z1038 u88 88)⟩,⟨(R Z1867 u98 98),(R (R Z5220 u62 62) u79 79),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2764 120),Z5638,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z264,(R Z4016 u8 8),Z6658,Z264⟩,⟨(R u93 Z1287 93),(R (R (R Z4797 u8 8) u20 20) u62 62),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,(R Z5314 u20 20),Z2107,Z2107⟩,⟨Z2990,(R Z5772 u62 62),Z2990,Z2990⟩⟩,⟨⟨Z476,(R (R Z4224 u79 79) u103 103),(R Z6982 u98 98),Z476⟩,⟨(R u76 Z1442 76),(R (R (R Z4881 u8 8) u62 62) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),Z5432,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,Z6036,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4416 u62 62),Z7517,(R u80 (R u76 Z816 76) 80)⟩,⟨Z1606,Z5127,Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z5537,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,Z6218,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,Z6524,(R u1 Z101 1)⟩,⟨(R u24 Z1107 24),(R Z4686 u62 62),Z7846,(R u24 Z1107 24)⟩,⟨Z1940,(R (R Z5239 u79 79) u103 103),Z1940,Z1940⟩,⟨Z2801,Z5671,Z2801,Z2801⟩⟩,⟨⟨Z291,(R Z4048 u8 8),Z6684,Z291⟩,⟨Z1341,(R Z4815 u8 8),Z1341,Z1341⟩,⟨Z2181,(R (R Z5338 u20 20) u62 62),Z2181,Z2181⟩,⟨Z3038,(R Z5818 u103 103),Z3038,Z3038⟩⟩,⟨⟨Z505,(R Z4256 u20 20),Z7023,Z505⟩,⟨(R u93 Z1484 93),(R Z5061 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z5458,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3321,Z6084,Z3321,Z3321⟩⟩,⟨⟨(R Z905 u20 20),Z4486,(R Z7565 u64 64),(R Z905 u20 20)⟩,⟨Z1725,(R Z5149 u103 103),Z1725,Z1725⟩,⟨(R u113 Z2549 113),(R Z5560 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z6262,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z6369,(R u1 Z12 1)⟩,⟨(R Z959 u20 20),(R Z4547 u62 62),Z7709,(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),Z5177,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z5597,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z3980 u8 8),(R (R Z6567 u64 64) u98 98),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1155 24),(R Z4762 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1990,(R (R Z5266 u62 62) u79 79),Z1990,Z1990⟩,⟨(R u120 Z2872 120),Z5719,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z332,(R Z4159 u103 103),Z6836,Z332⟩,⟨Z1377,(R (R Z4841 u8 8) u103 103),Z1377,Z1377⟩,⟨(R Z2236 u108 108),(R Z5376 u20 20),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z5964,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4320,Z7216,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1506 29),Z5092,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z5488,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3413,Z6138,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R Z6412 u98 98),(R u65 Z30 65)⟩,⟨Z1017,Z4587,(R Z7743 u98 98),Z1017⟩,⟨(R u44 Z1833 44),(R (R Z5203 u20 20) u79 79),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2678 u124 124),Z5620,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z190,(R Z4002 u8 8),Z6606,Z190⟩,⟨(R Z1199 u88 88),(R (R Z4783 u8 8) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2068 120),(R (R (R Z5290 u62 62) u79 79) u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2921 113),(R Z5745 u62 62),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4196 u79 79),(R Z6882 u64 64),(R u80 Z397 80)⟩,⟨Z1408,(R Z4863 u8 8),Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R (R Z5406 u20 20) u62 62),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3208,Z6010,Z3208,Z3208⟩⟩,⟨⟨(R Z694 u16 16),Z4369,Z7312,(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z5110,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),Z5520,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3464,Z6182,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R Z6448 u64 64),(R u65 Z64 65)⟩,⟨Z1042,(R Z4647 u103 103),Z7789,Z1042⟩,⟨Z1871,(R Z5225 u79 79),Z1871,Z1871⟩,⟨(R u120 Z2771 120),Z5653,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z275,(R Z4023 u8 8),Z6664,Z275⟩,⟨Z1304,(R Z4801 u8 8),Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R (R Z5319 u20 20) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2994 u124 124),Z5782,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4231 u79 79),(R Z6992 u98 98),(R u76 Z486 76)⟩,⟨Z1450,(R (R Z4887 u8 8) u62 62),Z1450,Z1450⟩,⟨(R u109 Z2325 109),Z5436,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u120 Z3298 120),Z6048,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4427,(R Z7525 u98 98),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1644 80),Z5132,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2521 113),(R Z5543 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,Z6226,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3837,(R Z6534 u98 98),(R u65 Z115 65)⟩,⟨Z1120,(R Z4703 u62 62),Z1120,Z1120⟩,⟨Z1949,(R (R Z5245 u62 62) u79 79),Z1949,Z1949⟩,⟨(R Z2809 u56 56),(R Z5682 u103 103),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z295,(R Z4126 u20 20),Z6692,Z295⟩,⟨Z1349,(R Z4819 u8 8),Z1349,Z1349⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z5344 u20 20) u103 103),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3044,(R Z5831 u103 103),Z3044,Z3044⟩⟩,⟨⟨Z528,(R Z4268 u20 20),(R Z7030 u64 64),Z528⟩,⟨(R u93 Z1488 93),(R (R Z5065 u79 79) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z5464,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3327,Z6092,Z3327,Z3327⟩⟩,⟨⟨Z920,Z4493,(R Z7611 u64 64),Z920⟩,⟨Z1734,(R Z5155 u62 62),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z5567,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,Z6274,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,Z6378,(R u1 Z18 1)⟩,⟨Z968,Z4554,(R Z7722 u64 64),Z968⟩,⟨Z1821,(R Z5185 u62 62),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z5601,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z3985 u8 8) u20 20),Z6578,(R u76 Z175 76)⟩,⟨Z1167,(R (R (R Z4768 u8 8) u20 20) u79 79),Z1167,Z1167⟩,⟨Z1996,(R Z5270 u79 79),Z1996,Z1996⟩,⟨(R u120 Z2880 120),(R Z5725 u103 103),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4166,(R Z6845 u98 98),(R (R Z350 u79 79) u103 103)⟩,⟨Z1383,(R (R Z4847 u8 8) u62 62),Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R (R Z5382 u20 20) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z5978,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4332,Z7243,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1529 93),Z5096,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2471 80),Z5494,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3424,Z6152,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z6420,(R u1 Z36 1)⟩,⟨Z1024,Z4600,(R Z7756 u98 98),Z1024⟩,⟨Z1837,(R Z5210 u79 79),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z5626 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4007 u8 8),Z6614,(R u65 Z221 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R Z4787 u8 8) u20 20),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u120 Z2073 120),(R (R Z5296 u62 62) u79 79),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2934 113),Z5754,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4210 u79 79),Z6908,(R u1 Z420 1)⟩,⟨Z1412,(R Z4869 u8 8),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z5418,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3234 u64 64),Z6018,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z714,Z4388,(R Z7356 u98 98),Z714⟩,⟨(R u29 Z1568 29),Z5117,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z5526,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,Z6198,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3794,Z6500,(R Z87 u98 98)⟩,⟨(R u93 Z1077 93),Z4656,Z7808,(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R Z5229 u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2775 120),Z5657,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z282,(R Z4030 u8 8),(R Z6672 u64 64),Z282⟩,⟨Z1321,(R (R Z4805 u8 8) u103 103),Z1321,Z1321⟩,⟨Z2146,(R (R Z5325 u20 20) u62 62),Z2146,Z2146⟩,⟨(R Z2998 u124 124),Z5797,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4246 u62 62) u79 79),(R Z6997 u98 98),(R u76 Z496 76)⟩,⟨(R Z1461 u124 124),(R Z4893 u8 8),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2330 45),(R Z5446 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u120 Z3305 120),(R Z6062 u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4450,Z7541,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5139,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5549 u62 62),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3555,Z6238,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R Z6546 u98 98),(R u65 Z125 65)⟩,⟨Z1139,(R Z4732 u62 62),Z1139,Z1139⟩,⟨(R Z1972 u98 98),(R (R Z5250 u79 79) u103 103),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u120 Z2815 120),Z5693,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z299,Z4136,(R Z6700 u64 64),Z299⟩,⟨Z1355,(R Z4825 u8 8),Z1355,Z1355⟩,⟨(R u44 Z2192 44),(R Z5353 u20 20),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z3048 u124 124),Z5846,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4278 u20 20),Z7087,(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z5071 u62 62) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R Z5471 u62 62),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z6100 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z924,(R Z4508 u62 62),(R Z7688 u98 98),Z924⟩,⟨Z1765,Z5159,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R Z5575 u62 62),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3618,Z6284,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,Z6386,(R u65 Z22 65)⟩,⟨Z972,Z4564,Z7730,Z972⟩,⟨Z1825,(R (R Z5194 u20 20) u79 79),Z1825,Z1825⟩,⟨Z2626,(R Z5609 u103 103),Z2626,Z2626⟩⟩,⟨⟨Z180,(R Z3990 u8 8),Z6586,Z180⟩,⟨Z1191,(R (R Z4773 u8 8) u79 79),Z1191,Z1191⟩,⟨Z2003,(R Z5278 u79 79),Z2003,Z2003⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z5731 u103 103),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u80 Z381 80),Z4171,(R Z6855 u64 64),(R u80 Z381 80)⟩,⟨Z1391,(R Z4852 u8 8),Z1391,Z1391⟩,⟨(R u44 Z2247 44),(R (R Z5388 u20 20) u62 62),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5990 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z618,(R Z4340 u103 103),Z7266,Z618⟩,⟨(R u93 Z1533 93),Z5102,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u108 108),Z5510,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3452,Z6160,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z6432,(R u1 Z40 1)⟩,⟨Z1031,(R Z4613 u62 62),(R Z7761 u98 98),Z1031⟩,⟨Z1854,(R (R Z5214 u79 79) u103 103),Z1854,Z1854⟩,⟨Z2734,Z5632,Z2734,Z2734⟩⟩,⟨⟨Z244,(R Z4012 u8 8),(R Z6626 u64 64),Z244⟩,⟨(R u29 Z1255 29),(R (R (R Z4791 u8 8) u20 20) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2078 u103 103),(R (R Z5305 u62 62) u79 79),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2978,(R Z5761 u103 103),Z2978,Z2978⟩⟩,⟨⟨Z455,(R Z4216 u79 79),(R Z6958 u64 64),Z455⟩,⟨(R u60 Z1420 60),(R Z4875 u8 8),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),(R Z5423 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3258,(R Z6026 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z748 u16 16),Z4400,(R Z7396 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z5121,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z5533,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,Z6210,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,Z6514,(R u1 Z91 1)⟩,⟨Z1095,Z4671,Z7840,Z1095⟩,⟨Z1930,(R Z5235 u79 79),Z1930,Z1930⟩,⟨Z2779,(R Z5664 u103 103),Z2779,Z2779⟩⟩,⟨⟨Z287,(R (R Z4043 u8 8) u62 62),Z6680,Z287⟩,⟨Z1328,(R (R Z4811 u8 8) u62 62),Z1328,Z1328⟩,⟨(R u44 Z2152 44),(R (R Z5332 u20 20) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3006 60),(R Z5805 u62 62),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4251 u79 79),(R Z7008 u64 64),(R u76 Z500 76)⟩,⟨(R u29 Z1473 29),(R (R Z5057 u20 20) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z5454,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3317,Z6070,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4467,(R Z7545 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5143,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z5553,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,(R Z6254 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R Z6554 u98 98),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),(R Z4754 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1976 u98 98),(R (R Z5256 u62 62) u79 79),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u120 Z2822 120),(R Z5709 u103 103),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z317,Z4143,(R Z6710 u64 64),Z317⟩,⟨Z1359,(R Z4829 u8 8),Z1359,Z1359⟩,⟨(R u44 Z2199 44),(R Z5358 u20 20),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 Z3054 60),(R Z5868 u62 62),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4295 u20 20),(R Z7127 u64 64),(R u76 Z546 76)⟩,⟨(R u93 Z1496 93),(R Z5078 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),Z5475,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3357,Z6114,Z3357,Z3357⟩⟩,⟨⟨Z930,(R Z4523 u103 103),(R Z7693 u98 98),Z930⟩,⟨Z1789,(R Z5165 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R Z5586 u62 62),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3633,Z6350,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z6364 u98 98),(R u1 Z8 1)⟩,⟨Z936,Z4534,(R Z7704 u64 64),Z936⟩,⟨(R Z1813 u103 103),Z5172,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z5592,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3886,(R Z6562 u98 98),(R (R Z163 u8 8) u12 12)⟩,⟨Z1148,(R Z4759 u8 8),Z1148,Z1148⟩,⟨Z1984,(R Z5261 u79 79),Z1984,Z1984⟩,⟨(R u120 Z2868 120),Z5716,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z324 u8 8),Z4152,Z6798,(R Z324 u8 8)⟩,⟨Z1370,(R (R Z4836 u8 8) u62 62),Z1370,Z1370⟩,⟨Z2232,(R Z5373 u20 20),Z2232,Z2232⟩,⟨(R u60 (R u44 Z3062 44) 60),Z5956,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4314,(R Z7169 u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1502 29),Z5088,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),(R Z5482 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3384,(R Z6130 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R Z6400 u64 64),(R u65 Z27 65)⟩,⟨Z985,Z4572,(R Z7738 u98 98),Z985⟩,⟨Z1830,(R (R Z5199 u20 20) u79 79),Z1830,Z1830⟩,⟨(R u120 Z2666 120),(R Z5617 u103 103),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u76 Z185 76),(R Z3996 u8 8),Z6596,(R u76 Z185 76)⟩,⟨(R Z1196 u88 88),(R (R Z4778 u8 8) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,(R (R Z5285 u79 79) u103 103),Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z5738,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z390 80),Z4187,(R Z6873 u64 64),(R u80 Z390 80)⟩,⟨Z1404,(R Z4859 u8 8),Z1404,Z1404⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z5401 u20 20) u62 62),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3205,Z6000,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4352,Z7285,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5107 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z5515,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3460,Z6170,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z6442,(R u1 Z45 1)⟩,⟨Z1039,(R Z4631 u103 103),Z7773,Z1039⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5221 u79 79),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2768,(R Z5645 u62 62),Z2768,Z2768⟩⟩,⟨⟨Z265,(R (R Z4019 u8 8) u103 103),Z6660,Z265⟩,⟨(R u93 Z1292 93),(R (R Z4798 u8 8) u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R Z5315 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,Z5773,Z2991,Z2991⟩⟩,⟨⟨Z478,(R Z4226 u79 79),Z6984,Z478⟩,⟨Z1444,(R (R Z4882 u8 8) u103 103),Z1444,Z1444⟩,⟨(R u109 Z2322 109),Z5433,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3292 120),Z6038,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 Z817 80),Z4422,Z7519,(R u80 Z817 80)⟩,⟨(R u24 Z1611 24),Z5129,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2516 113),(R Z5540 u62 62),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z6220,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,Z6528,(R u1 Z102 1)⟩,⟨(R u24 Z1108 24),(R Z4687 u62 62),(R Z7848 u64 64),(R u24 Z1108 24)⟩,⟨Z1943,(R Z5240 u79 79),Z1943,Z1943⟩,⟨Z2804,Z5673,Z2804,Z2804⟩⟩,⟨⟨Z292,(R Z4122 u79 79),(R Z6686 u64 64),Z292⟩,⟨Z1342,(R Z4816 u8 8),Z1342,Z1342⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5340 u20 20),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3041,(R (R Z5821 u62 62) u103 103),Z3041,Z3041⟩⟩,⟨⟨Z510,(R Z4258 u20 20),(R Z7026 u64 64),Z510⟩,⟨(R u93 Z1485 93),(R Z5062 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z5459,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,Z6086,Z3323,Z3323⟩⟩,⟨⟨(R Z906 u20 20),Z4488,(R Z7578 u98 98),(R Z906 u20 20)⟩,⟨Z1729,Z5150,Z1729,Z1729⟩,⟨(R u113 Z2550 113),(R Z5561 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,Z6264,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z6370,(R u1 Z13 1)⟩,⟨(R Z960 u20 20),Z4550,(R Z7711 u64 64),(R Z960 u20 20)⟩,⟨Z1818,Z5178,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z5598,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z3982 u8 8) u79 79),(R (R Z6568 u64 64) u98 98),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1157 24),(R Z4763 u8 8),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1993,(R Z5267 u79 79),Z1993,Z1993⟩,⟨(R u120 Z2874 120),Z5720,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z347 u79 79),Z4162,(R Z6839 u98 98),(R Z347 u79 79)⟩,⟨Z1380,(R Z4842 u8 8),Z1380,Z1380⟩,⟨(R Z2237 u108 108),(R Z5377 u20 20),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z5966,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4325,(R Z7238 u98 98),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1508 29),Z5093,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z5489,Z2435,Z2435⟩,⟨Z3417,Z6146,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,Z6414,(R u65 Z31 65)⟩,⟨Z1018,Z4588,(R Z7745 u98 98),Z1018⟩,⟨Z1834,(R (R (R Z5206 u20 20) u62 62) u79 79),Z1834,Z1834⟩,⟨Z2681,(R Z5623 u62 62),Z2681,Z2681⟩⟩,⟨⟨Z194,(R Z4003 u8 8),Z6608,Z194⟩,⟨Z1200,(R (R Z4784 u8 8) u20 20),Z1200,Z1200⟩,⟨Z2069,(R (R Z5291 u79 79) u103 103),Z2069,Z2069⟩,⟨(R u113 Z2927 113),Z5746,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4199 u79 79),Z6885,(R Z402 u88 88)⟩,⟨Z1409,(R (R Z4866 u8 8) u62 62),Z1409,Z1409⟩,⟨(R u45 Z2305 45),(R Z5407 u20 20),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3209,Z6012,Z3209,Z3209⟩⟩,⟨⟨(R Z695 u16 16),Z4382,Z7314,(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5113 u62 62),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),Z5522,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3465,Z6192,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R Z6494 u98 98),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z4651,(R Z7795 u64 64),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),(R Z5226 u79 79),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2772 120),Z5654,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z276,(R Z4024 u8 8),Z6666,Z276⟩,⟨Z1307,(R Z4802 u8 8),Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R Z5320 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2995 u124 124),(R Z5788 u62 62),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4232 u79 79),(R Z6993 u98 98),(R u76 Z488 76)⟩,⟨(R u76 Z1451 76),(R Z4888 u8 8),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2326 109),Z5438,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3299 120),Z6050,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R Z827 u79 79) 80),Z4432,Z7531,(R u80 (R Z827 u79 79) 80)⟩,⟨(R u80 Z1648 80),Z5133,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2522,Z5544,Z2522,Z2522⟩,⟨Z3546,Z6228,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z6536 u98 98),(R u65 Z116 65)⟩,⟨Z1127,Z4707,Z1127,Z1127⟩,⟨Z1960,(R Z5246 u79 79),Z1960,Z1960⟩,⟨(R Z2810 u56 56),Z5688,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z296,(R Z4128 u20 20),Z6694,Z296⟩,⟨Z1352,(R Z4820 u8 8),Z1352,Z1352⟩,⟨(R Z2187 u98 98),(R Z5345 u20 20),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3045,Z5838,Z3045,Z3045⟩⟩,⟨⟨Z529,(R Z4270 u20 20),(R Z7035 u64 64),Z529⟩,⟨(R u93 Z1489 93),(R Z5066 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R Z5465 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,Z6094,Z3328,Z3328⟩⟩,⟨⟨Z921,Z4494,Z7625,Z921⟩,⟨Z1735,Z5156,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z5570 u62 62),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,Z6276,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,Z6380,(R u65 Z19 65)⟩,⟨Z969,Z4556,Z7724,Z969⟩,⟨Z1822,Z5186,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z5603,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z3986 u8 8) u20 20),Z6580,(R u76 Z176 76)⟩,⟨Z1174,(R (R Z4769 u8 8) u79 79),Z1174,Z1174⟩,⟨Z1998,(R Z5272 u79 79),Z1998,Z1998⟩,⟨(R u120 Z2883 120),(R Z5726 u103 103),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4167,(R (R Z6847 u64 64) u98 98),(R (R Z351 u79 79) u103 103)⟩,⟨Z1384,(R Z4849 u8 8),Z1384,Z1384⟩,⟨Z2241,(R Z5383 u20 20),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3125 29) 45),Z5980,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u76 Z605 76),Z4334,Z7245,(R u76 Z605 76)⟩,⟨(R u93 Z1530 93),Z5097,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2476 80),(R Z5497 u62 62),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3427,Z6154,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z6426,(R u1 Z37 1)⟩,⟨Z1025,Z4602,(R Z7757 u98 98),Z1025⟩,⟨(R u44 Z1838 44),(R Z5211 u79 79),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2719 113),(R Z5627 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4008 u8 8),Z6616,(R u65 Z226 65)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R Z4788 u8 8) u20 20),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z2074,(R Z5297 u79 79),Z2074,Z2074⟩,⟨Z2942,Z5755,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z421 1),(R Z4211 u79 79),Z6921,(R u1 Z421 1)⟩,⟨Z1413,(R Z4870 u8 8),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z5419,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3235 u64 64),Z6020,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z715,(R Z4390 u103 103),Z7364,Z715⟩,⟨(R u29 Z1569 29),Z5118,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z5527,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,Z6200,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z6502,Z88⟩,⟨(R u93 Z1082 93),(R Z4666 u62 62),Z7810,(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),(R Z5230 u79 79),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2776 120),Z5658,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z283,(R Z4031 u8 8),Z6674,Z283⟩,⟨Z1322,(R Z4806 u8 8),Z1322,Z1322⟩,⟨(R u44 Z2147 44),(R Z5328 u20 20),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2999,(R Z5800 u62 62),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4247 u62 62) u79 79),(R (R Z7000 u64 64) u98 98),(R u76 Z497 76)⟩,⟨(R u29 Z1469 29),(R (R Z4896 u8 8) u62 62),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z5447,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3306,(R Z6064 u98 98),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4451,Z7542,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5140 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z5550,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3563,Z6242,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z6548 u98 98),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z4751 u8 8) u79 79),Z1140,Z1140⟩,⟨(R Z1973 u98 98),(R Z5251 u79 79),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u120 Z2817 120),(R Z5700 u62 62),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z300,Z4138,Z6704,Z300⟩,⟨Z1356,(R Z4826 u8 8),Z1356,Z1356⟩,⟨(R u44 Z2193 44),(R (R Z5355 u20 20) u103 103),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3049 u124 124),(R Z5852 u62 62),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4280 u20 20),(R Z7106 u64 64),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),(R Z5072 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),Z5472,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,Z6102,Z3351,Z3351⟩⟩,⟨⟨Z926,Z4512,(R Z7689 u98 98),Z926⟩,⟨Z1770,Z5160,Z1770,Z1770⟩,⟨(R u49 Z2577 49),Z5576,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3619,Z6286,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z6388,(R u65 Z23 65)⟩,⟨Z979,Z4566,(R Z7731 u64 64),Z979⟩,⟨(R u44 Z1826 44),(R (R Z5195 u20 20) u79 79),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,Z5610,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z181 76),(R Z3991 u8 8),Z6588,(R u76 Z181 76)⟩,⟨Z1192,(R (R Z4774 u8 8) u79 79),Z1192,Z1192⟩,⟨Z2030,(R Z5279 u79 79),Z2030,Z2030⟩,⟨(R u120 (R Z2890 u88 88) 120),Z5732,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z383,(R Z4182 u62 62),Z6857,Z383⟩,⟨Z1394,(R Z4853 u8 8),Z1394,Z1394⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z5391 u20 20) u103 103),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5992 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4343,Z7278,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5103,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z5511,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,Z6162,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,Z6434,(R u1 Z41 1)⟩,⟨Z1035,(R Z4614 u62 62),(R (R Z7762 u64 64) u98 98),Z1035⟩,⟨Z1863,(R Z5215 u79 79),Z1863,Z1863⟩,⟨(R Z2757 u56 56),Z5633,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z247,(R Z4013 u8 8),(R Z6628 u64 64),Z247⟩,⟨Z1278,(R (R Z4792 u8 8) u20 20),Z1278,Z1278⟩,⟨Z2083,(R Z5306 u79 79),Z2083,Z2083⟩,⟨Z2979,(R Z5762 u103 103),Z2979,Z2979⟩⟩,⟨⟨Z459,(R Z4219 u79 79),Z6962,Z459⟩,⟨(R u60 Z1426 60),(R (R Z4876 u8 8) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2318 109),Z5424,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3259,(R Z6028 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z750,Z4403,Z7493,Z750⟩,⟨(R u93 Z1590 93),Z5122,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z5534 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z6212,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,Z6516,(R u1 Z92 1)⟩,⟨(R u24 Z1096 24),Z4674,(R Z7841 u64 64),(R u24 Z1096 24)⟩,⟨Z1931,(R Z5236 u79 79),Z1931,Z1931⟩,⟨Z2780,Z5666,Z2780,Z2780⟩⟩,⟨⟨Z288,(R (R Z4044 u8 8) u62 62),Z6681,Z288⟩,⟨Z1329,(R Z4812 u8 8),Z1329,Z1329⟩,⟨Z2155,(R Z5333 u20 20),Z2155,Z2155⟩,⟨(R u60 Z3009 60),(R Z5809 u62 62),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4252 u79 79),Z7010,(R u76 Z501 76)⟩,⟨(R u29 Z1476 29),(R Z5058 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2338 45),Z5455,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3318,Z6078,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4470,Z7552,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5146 u62 62),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z5554,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3572,(R Z6256 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R Z6555 u98 98),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R Z4755 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1978,(R Z5257 u79 79),Z1978,Z1978⟩,⟨Z2828,Z5710,Z2828,Z2828⟩⟩,⟨⟨Z318,Z4144,(R Z6712 u64 64),Z318⟩,⟨Z1360,(R (R Z4830 u8 8) u103 103),Z1360,Z1360⟩,⟨Z2204,(R (R Z5361 u20 20) u62 62),Z2204,Z2204⟩,⟨(R u60 (R u44 Z3055 44) 60),Z5899,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4306 u20 20) u62 62),(R Z7131 u98 98),(R u76 Z547 76)⟩,⟨(R u93 Z1497 93),(R Z5079 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z5476,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3359,Z6118,Z3359,Z3359⟩⟩,⟨⟨Z931,Z4526,(R Z7694 u98 98),Z931⟩,⟨Z1799,(R Z5166 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z5588,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3635,Z6352,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39152 ok39152)
