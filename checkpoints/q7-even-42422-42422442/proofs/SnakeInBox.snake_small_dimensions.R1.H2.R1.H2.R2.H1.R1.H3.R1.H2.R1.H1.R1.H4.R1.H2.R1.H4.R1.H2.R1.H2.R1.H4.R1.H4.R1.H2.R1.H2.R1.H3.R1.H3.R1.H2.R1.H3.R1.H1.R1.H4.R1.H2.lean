import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s33209 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 7305703369191469744150) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 14228414548) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 8264961099116549947444) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1062939682415673380) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3195253) (lf 9076680886557006659632) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 109961632350236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 9150485886046581620800) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 7305577260705321746440) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 1134993975838007326) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 1008893184392675358) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 136353133035596) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389332) (lf 6789041407241773760524) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10478164980977407000588) (lf 1135007172595253302) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1007667) (lf 8855401020266358947884) (lf 1007667) (lf 1007667)) (node (lf 2056415) (lf 1098963530357309448) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 7674584203072756809742) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1089541) (lf 3440955) (lf 9076689879462610255894) (lf 1089541)) (node (lf 1450121) (lf 16107462768) (lf 1450121) (lf 1450121)) (node (lf 117111747289221) (lf 1008905279020580916) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 1071953478740197424) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167751181) (lf 3383707) (lf 7674737348549831868472) (lf 5167751181)) (node (lf 7583703087) (lf 9150548916650155622428) (lf 7583703087) (lf 7583703087)) (node (lf 114912724033677) (lf 123158187999296) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 7305649318299359805448) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810733704834072708) (lf 1080958479508570156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93694038668630720082395158) (lf 9298275992726942973982) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 117661971955796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664330421) (lf 8707538819708075819020) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546511) (lf 12886237248) (lf 10671546511) (lf 10671546511)) (node (lf 2056347) (lf 7896026214343152943150) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 828739305504964620) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 9002839848374808018958) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 59926672416781) (lf 7379472334386467536924) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035937878814244998) (lf 138550545711156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2040039) (lf 936857584546742342) (lf 2040039) (lf 2040039))) (node (node (lf 3154370575) (lf 89620667285532) (lf 9076734940747651481668) (lf 3154370575)) (node (lf 1080969475564880044) (lf 7379481342685233922078) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 61028197523471) (lf 9150539933640156676168) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 8707655911099364409352) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145171) (lf 1080959579020197934) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 98967589650476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 9298240000213807661152) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 7305739392490930634764) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 319523) (lf 112163272900684) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 109962840309806) (lf 16980123837) (lf 16980123837)) (node (lf 6375989279) (lf 828747553117241358) (lf 6375989279) (lf 6375989279)) (node (lf 3358995) (lf 7674521155976508391444) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 9002893904764476096550) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 7822230220953321111580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512069) (lf 117659958689846) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 6051171642093026263048) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288457225) (lf 783715955963707422) (lf 3288457225) (lf 3288457225)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 1080976068271784012) (lf 7584096337) (lf 7584096337)) (node (lf 16174948529) (lf 7674737322161552801800) (lf 16174948529) (lf 16174948529))) (node (node (lf 466967) (lf 1080971125033140276) (lf 466967) (lf 466967)) (node (lf 12416639157) (lf 109962706092076) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449786155080) (lf 738675560167014408) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121131065) (lf 6789068429939049660430) (lf 8121131065) (lf 8121131065))) (node (node (lf 15369412773) (lf 131948912164931) (lf 15369412773) (lf 15369412773)) (node (lf 12953575583) (lf 8855401021365870575662) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 891797948303196180) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 9002803823975835500566) (lf 1335429)) (node (lf 11208532105) (lf 1080987066810892384) (lf 11208532105) (lf 11208532105)) (node (lf 1728707) (lf 7822284277342989189172) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 792724804284579878) (lf 2007269) (lf 2007269))) (node (node (lf 11476770955) (lf 3277175) (lf 9002902917461288992816) (lf 11476770955)) (node (lf 131403384938639) (lf 8265060165114212745244) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 112163071557696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 9002677715489687502856) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 783720904101576748) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 9150539910550412492830) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1117010363385823310) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 8707502790911056789516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312397) (lf 900825489529700416) (lf 10537312397) (lf 10537312397)) (node (lf 1548459) (lf 9298167914032467279916) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 698139315498287116) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 6789194530728616263694) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 6494001601647080685604) (lf 4630585349)) (node (lf 3154485291) (lf 16644333688) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 8265096207105371308084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892551) (lf 1130511270958104632) (lf 1892551) (lf 1892551))) (node (node (lf 112711552835723) (lf 734173611149213724) (lf 8781587028970692018232) (lf 112711552835723)) (node (lf 7583834161) (lf 123155772080156) (lf 7583834161) (lf 7583834161)) (node (lf 130305886822541) (lf 9298276011418640646208) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 9076536749378697986056) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 1135001675037114412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 7527055302971760164908) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 9150666041026793046100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618382004) (lf 6789140486433576091660) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14966579343) (lf 109962102161480) (lf 14966579343) (lf 14966579343)) (node (lf 4362575917) (lf 7822284274044454305838) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1062934733606715404) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 8781532962685419290638) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 8707755005684329529380) (lf 7231862348606289805445)) (node (lf 90673421184014633310388236) (lf 8855211860285916020764) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 109963377180726) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983305) (lf 5239505895649074839560) (lf 16711983305) (lf 16711983305))) (node (node (lf 81605370723245044522893318) (lf 963856087936163868) (lf 8781587036667273412678) (lf 81605370723245044522893318)) (node (lf 7717969971) (lf 8264925058224903012382) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 9298122893429356281928) (lf 1712209) (lf 1712209)) (node (lf 7584211025) (lf 7231952413996934955016) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782145159) (lf 11678277678) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 7379562415175108132908) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 138553498501216) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1117028513516142806) (lf 7305793435686459179020) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1466531) (lf 1080976071694614604) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 954858784151945262) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 936833944174329870) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 9002749779680795328532) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 8781587019075087368230) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 9297969746852769595420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512009) (lf 123157516910646) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478797) (lf 7231763262812585050120) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5435924489) (lf 900809546275553310) (lf 5435924489) (lf 5435924489)) (node (lf 93089501971846011145191444) (lf 7527172388865490616350) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353737) (lf 9150539935839179931724) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986896947) (lf 9076689871766028861448) (lf 7986896947) (lf 7986896947))) (node (node (lf 466953) (lf 1135014320561684532) (lf 466953) (lf 466953)) (node (lf 16711622839) (lf 8265060173910305767468) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 1130500272620437512) (lf 778315) (lf 778315)) (node (lf 16712130745) (lf 6124994650483552600078) (lf 16712130745) (lf 16712130745))) (node (node (lf 8412526040113556504708) (lf 138546787237955) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 8855446057362144362542) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1130537656821645332) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 9076689878363098628116) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 7674674279463350894614) (lf 1335431)) (node (lf 1515687) (lf 1135030264486920288) (lf 1515687) (lf 1515687)) (node (lf 97926681079912863791333380) (lf 105565196386356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1071947981182058534) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3219847) (lf 9003074054247129382960) (lf 13624500363)) (node (lf 8781505959783715651726) (lf 112160655638556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939107644646129676) (lf 8855392024062220468288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091597) (lf 7231799291609604079624) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704687637) (lf 900814494413422636) (lf 5704687637) (lf 5704687637)) (node (lf 1499191) (lf 9150548917749667250206) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 15033172046) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 6493920523659648335884) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121506572181645) (lf 954868685058244672) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 131952938975276) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 738675560435449868) (lf 6510321741) (lf 6510321741)) (node (lf 8389533793) (lf 8707655914397899292686) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 6789194542823244169252) (lf 4630683653)) (node (lf 11745452171) (lf 16912449603) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768226848834) (lf 117659824472116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 1130537659237564472) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 878297595318222876) (lf 7674737355146901635140) (lf 112711552966797)) (node (lf 132503030849709) (lf 9298275991627431346204) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707800064226900869260) (lf 7822338331533634011208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143398363182) (lf 7674593206973476683784) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2080563207) (lf 13087637548) (lf 2080563207) (lf 2080563207)) (node (lf 135802102669479) (lf 8855220876281263800364) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839052823) (lf 136353669906516) (lf 5839052823) (lf 5839052823)) (node (lf 2023543) (lf 9002749775282748817420) (lf 2023543) (lf 2023543))) (node (node (lf 15101075615) (lf 1080973874818842696) (lf 15101075615) (lf 15101075615)) (node (lf 4094074909) (lf 9150449847353957941294) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 666610818430959630) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 8707800029585975410702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 7305703377987562766374) (lf 4764803079)) (node (lf 130304007577771) (lf 7822203199355556839452) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 1008906378532208694) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040049) (lf 6493884492663606050824) (lf 2040049) (lf 2040049))) (node (node (lf 86871016292486) (lf 1134996726765027356) (lf 9076861042636729712710) (lf 86871016292486)) (node (lf 12282388627) (lf 7822230222052832739358) (lf 12282388627) (lf 12282388627)) (node (lf 5436465225) (lf 123158724870216) (lf 5436465225) (lf 5436465225)) (node (lf 7583965233) (lf 8781478916191355863048) (lf 7583965233) (lf 7583965233))) (node (node (lf 963870385950048390) (lf 864790095440904244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023607) (lf 8265006130714777223212) (lf 66524816023607) (lf 66524816023607)) (node (lf 712777) (lf 138555109113976) (lf 712777) (lf 712777)) (node (lf 1117028512710705334) (lf 8707754992490189996044) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10773348927599370608674) (lf 1135019269370642508) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592311) (lf 1116988373153202222) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 1130538755930636302) (lf 15101305041) (lf 15101305041)) (node (lf 3522845) (lf 7305703368091958116372) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7674674293757002055728) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 100066027552796) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399305) (lf 9298276005921082507318) (lf 14027399305) (lf 14027399305)) (node (lf 62129722466349) (lf 8781289765007005958152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225023080049508360) (lf 954852741804097566) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101716973740181) (lf 9298059819944828796958) (lf 101716973740181) (lf 101716973740181)) (node (lf 131956429430984) (lf 9150548943038434689100) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577880243) (lf 9076734907762302648328) (lf 16577880243) (lf 16577880243))) (node (node (lf 221203) (lf 864791194952532022) (lf 221203) (lf 221203)) (node (lf 16711688377) (lf 1080958476085739564) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608356753915930) (lf 1130511267736879112) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007731) (lf 7674521152677973508110) (lf 1007731) (lf 1007731))) (node (node (lf 10847144907794593103878) (lf 1597518) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575601) (lf 9150666020136072118318) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 1130500273559961622) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 6125057705276382412822) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597579) (lf 3178809) (lf 7674728322658879438870) (lf 1597579)) (node (lf 1515685) (lf 15033983072) (lf 1515685) (lf 1515685)) (node (lf 112713432342661) (lf 109963242962996) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 891809493645049904) (lf 15369543845) (lf 15369543845))) (node (node (lf 1946263557) (lf 3441021) (lf 7674728341350577111096) (lf 1946263557)) (node (lf 35737416622125) (lf 8855392004271011168284) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 117660629778496) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 8781325793804024987656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626117) (lf 94568939372588) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 123155906297886) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319253) (lf 16643981390) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 8707529812508821061644) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960965571011592206) (lf 1080969471201927232) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466523) (lf 8264952088618760306734) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 792710508485935116) (lf 8389369941) (lf 8389369941)) (node (lf 8121098305) (lf 7305739393590442262542) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 9002803831672416895012) (lf 11074084997)) (node (lf 26941055131685) (lf 7526983236581629083676) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 123157382692916) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081639) (lf 936856485035114564) (lf 16712081639) (lf 16712081639))) (node (node (lf 918828892453707914) (lf 900827138327379996) (lf 9076689904751377694788) (lf 918828892453707914)) (node (lf 12953460909) (lf 7527046288075924013086) (lf 12953460909) (lf 12953460909)) (node (lf 61028331806795) (lf 1135017065582280776) (lf 61028331806795) (lf 61028331806795)) (node (lf 1080995317913796782) (lf 6789194527430081380360) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238650327059) (lf 95668451000366) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322647) (lf 7527082324569524437036) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164807) (lf 131955757547606) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798700558169410289718) (lf 7305703363693911605260) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 123158188507292) (lf 13422362691) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107741) (lf 900815588220796974) (lf 8389107741) (lf 8389107741)) (node (lf 6510338127) (lf 747682759824424974) (lf 6510338127) (lf 6510338127)) (node (lf 3408145) (lf 9076861011850404134926) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 7305739406784581795878) (lf 4764917767)) (node (lf 130304007577741) (lf 95667980976156) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899512329) (lf 9150539923744552026166) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 7674476113383164837896) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 10469531676) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 7084369466302363254814) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 9298276015816687157320) (lf 6510223437) (lf 6510223437)) (node (lf 132507191877809) (lf 8707745983091911983112) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825393685) (lf 1008905279020367907) (lf 3825393685) (lf 3825393685)) (node (lf 8120639541) (lf 7527172396562072010796) (lf 8120639541) (lf 8120639541)) (node (lf 991317) (lf 698139315229851656) (lf 991317) (lf 991317)) (node (lf 991351) (lf 9076861010750892507148) (lf 991351) (lf 991351))) (node (node (lf 12148121765) (lf 116559171977294) (lf 12148121765) (lf 12148121765)) (node (lf 4228309023) (lf 8265096203806836424750) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 792718756500865044) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 7674674278363839266836) (lf 3473695) (lf 3473695)))) (node (node (node (lf 598025) (lf 3309933) (lf 7305793455477668479024) (lf 598025)) (node (lf 25841409253391) (lf 105563585773596) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 900825483825446976) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 6124985639985762959368) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 82814444134824463330082835) (lf 1080971123556745246) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 8855355976573503766558) (lf 103916265447573) (lf 103916265447573)) (node (lf 102158438002440724053245970) (lf 9298167931624653324364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 9076870015751124008968) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269907) (lf 963870386754863158) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 8855392013067104190508) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 1062934733338279944) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 6493992582353198022670) (lf 2056427) (lf 2056427))) (node (node (lf 11745419399) (lf 1117009266760155220) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 136351119769646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 792723704772952100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 6494001593950499291158) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1106053) (lf 3457327) (lf 7674638250666331865110) (lf 1106053)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 9150404814656219037748) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1130533259848810532) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3277173) (lf 7674737344151785357360) (lf 5033287691)) (node (lf 131403519221903) (lf 918820091125661724) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 109964048269376) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 7674512142180183867400) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 10940039198) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 1080950779504345118) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 138552156323916) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582258228) (lf 7231763265011608305676) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10478164998020038606868) (lf 12215148598) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 117659287601196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 1107970729612066824) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703804) (lf 8781388847497343172622) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 872488965) (lf 3473723) (lf 9076734915458884042774) (lf 872488965)) (node (lf 1515657) (lf 16107044931) (lf 1515657) (lf 1515657)) (node (lf 8412670172896167502018) (lf 1116991671688085556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1098975076504469552) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 3178881) (lf 8707755016679445807160) (lf 42334217805837)) (node (lf 4362477613) (lf 117658213859356) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301325) (lf 9150666030031676768320) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855504637150434525356) (lf 7674584199774221926408) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954848892909928580) (lf 1080971124496269356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 136350046027806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 8855446078252865290324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 134705544077493) (lf 9076473701182937939980) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12819095703) (lf 12885450816) (lf 12819095703) (lf 12819095703)) (node (lf 9224227824150015983770) (lf 8264961095818015064110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 882790748511567884) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 7305793436785970806798) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 59926403915789) (lf 7527046286976412385308) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 8265006136212335362102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892553) (lf 1062958374113345606) (lf 1892553) (lf 1892553))) (node (node (lf 5301854223) (lf 85767142006812) (lf 9003074065242245660740) (lf 5301854223)) (node (lf 1466419) (lf 7527055295275178770462) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 9298113886230101524552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 8781442887394336833544) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488007) (lf 1080971124630487086) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 7527091331768779194412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 131956428636256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775308983) (lf 7674674273965792755724) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351843) (lf 954875282128011340) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 828740405016592398) (lf 15101321431) (lf 15101321431)) (node (lf 3408153) (lf 6125057704176870785044) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 7674737338654227218470) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 7896017197248293535772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 8855446061760190873654) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 6124958618387998687240) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435940873) (lf 810737553727979550) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864357) (lf 7379562407478526738462) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 13690847308) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919390896) (lf 8707754990291166740488) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825377289) (lf 1116991674574110772) (lf 3825377289) (lf 3825377289)) (node (lf 136901614297269) (lf 918828887218683948) (lf 136901614297269) (lf 136901614297269)) (node (lf 778333) (lf 747682759421771784) (lf 778333) (lf 778333)) (node (lf 991289) (lf 7674512145478718750734) (lf 991289) (lf 991289))) (node (node (lf 99517413499013) (lf 136350381572174) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 9150548926545760272430) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 936833944576983060) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 9002893894868871446548) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 9076590800270807924758) (lf 1597573)) (node (lf 1368229) (lf 1080987068958376032) (lf 1368229) (lf 1368229)) (node (lf 1613893) (lf 7896071253637961613364) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 1130504672680280102) (lf 1876165) (lf 1876165))) (node (node (lf 13624254603) (lf 3342711) (lf 9076689893756261417008) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 8855355975473992138780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344237589254090412032012) (lf 963875879145553984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091621) (lf 9076464691784659927048) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3556941843) (lf 878297596391964716) (lf 3556941843) (lf 3556941843)) (node (lf 9002839869819446395028) (lf 9298113863140357341214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433477) (lf 14362001486) (lf 7852433477) (lf 7852433477)) (node (lf 136905641320661) (lf 8781289767206029213708) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12684861589) (lf 900827140743299136) (lf 12684861589) (lf 12684861589)) (node (lf 1548443) (lf 123156845821996) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 666609718919331852) (lf 1663131) (lf 1663131)) (node (lf 8389599345) (lf 7231916388498450808846) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 6789149506826970382372) (lf 2483134469)) (node (lf 11745468587) (lf 16643981379) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 9150539922645040398388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892519) (lf 1130512370469748792) (lf 1892519) (lf 1892519))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 9002947957855609290808) (lf 95118293049477)) (node (lf 11216124835161333678124) (lf 9150666010240467468316) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306960629901) (lf 136352327729216) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856700463) (lf 6494001586253917896712) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954862087519248516) (lf 1135014320024813612) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091735) (lf 7822203208151649861676) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653250196) (lf 9298239993616737894484) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150688575524852891828) (lf 7305649320498383061004) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191210140077751713934) (lf 109956397858883) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1130533258238197772) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 9002893891570336563214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3424585) (lf 9076861023945032040484) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 9150359765465805717532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 7896125297933001785398) (lf 4899528773) (lf 4899528773)) (node (lf 2040037) (lf 5460866824533992112136) (lf 2040037) (lf 2040037))) (node (node (lf 96217938911371) (lf 1008895937198424092) (lf 9002947965552190685254) (lf 96217938911371)) (node (lf 12282405043) (lf 8855220868584682405918) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 117661166649416) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210993) (lf 7305739390291907379208) (lf 7584210993) (lf 7584210993))) (node (node (lf 819742003734659206) (lf 11677491246) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655861) (lf 7527136367765052981292) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553853078) (lf 9298276037806919712880) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117028513516142774) (lf 7674728317161321299980) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1351717) (lf 1080976068271767619) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 963865983540903982) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 1062934733740933134) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 6789149498030877360148) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 9076861025044543668262) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 98966515908636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399365) (lf 9150666024534118629430) (lf 14027399365) (lf 14027399365)) (node (lf 59930564993069) (lf 7305550239107557474312) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5436219405) (lf 900827138461597726) (lf 5436219405) (lf 5436219405)) (node (lf 93091568025198314593337380) (lf 900806792127774750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 9298113888429124780108) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 8707800026287440527368) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261038683465875464) (lf 12080930868) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953526453) (lf 9150503889449974857772) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 828747552714588168) (lf 1007711) (lf 1007711)) (node (lf 16712114361) (lf 6493929531958414721038) (lf 16712114361) (lf 16712114361))) (node (node (lf 1368103) (lf 138551552344142) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 9150593962542034059310) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 738675561106538518) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 9002947938064399990804) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 9002839852772854530070) (lf 1597575)) (node (lf 1368201) (lf 15033172003) (lf 1368201) (lf 1368201)) (node (lf 97926681115941660810297348) (lf 7527172400960118521908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 828759098861748272) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 9076861030542101807152) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 1116978477548552220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 9150539929242110165056) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091565) (lf 7305586267904576503816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 900827139401121836) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 117658348077086) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726246480931749908) (lf 1117024657037197390) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028069) (lf 6789068428839538032652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117414155484147122316) (lf 963875884313002048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 9298276000423524368428) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 1130493675819008012) (lf 8389402717) (lf 8389402717)) (node (lf 8389533761) (lf 8781442890692871716878) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 7231916400593078714404) (lf 4630814725)) (node (lf 15772016811) (lf 16913031292) (lf 15772016811) (lf 15772016811)) (node (lf 98531217785703672605851654) (lf 8855446060660679245876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1130538758749208632) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 810737553593761820) (lf 8707755023276515573828) (lf 774704907278172292)) (node (lf 12953460911) (lf 136349911810076) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132620) (lf 112163608428616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 8707610875103090622472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691241495) (lf 864786796906020910) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669463) (lf 9150368781461153497132) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667543) (lf 138552693194836) (lf 7986667543) (lf 7986667543)) (node (lf 66528440377399) (lf 6789149493632830849036) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15101075613) (lf 1117002669690388552) (lf 15101075613) (lf 15101075613)) (node (lf 8389107765) (lf 9298023799943902789678) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 698140415144149006) (lf 14832738461) (lf 14832738461)) (node (lf 3358987) (lf 8781587005880947834894) (lf 3358987) (lf 3358987)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 7674638259462424887334) (lf 2617368583)) (node (lf 130303739125925) (lf 7895990175650529263644) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528713) (lf 12214452278) (lf 4899528713) (lf 4899528713)) (node (lf 1974473) (lf 6789032397843495747592) (lf 1974473) (lf 1974473))) (node (node (lf 95667109314694) (lf 1134992876326379548) (lf 9076861048134287851600) (lf 95667109314694)) (node (lf 16308953267) (lf 7896017198347805163550) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 9150666034429723279432) (lf 6510223439) (lf 6510223439)) (node (lf 16175194349) (lf 9076626821371245559816) (lf 16175194349) (lf 16175194349))) (node (node (lf 963870386419851398) (lf 98966985883700) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120639543) (lf 8855301941074556616748) (lf 8120639543) (lf 8120639543)) (node (lf 991319) (lf 698134917183275016) (lf 991319) (lf 991319)) (node (lf 1112522164304265398) (lf 8707800028486463782924) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773348923200854310916) (lf 13691543628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 1135002771931119662) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 698140415546802196) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359007) (lf 7674638249566820237332) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3195235) (lf 8707691961886615994416) (lf 1122313)) (node (lf 26941189316623) (lf 7822284264148849655836) (lf 26941189316623) (lf 26941189316623)) (node (lf 936859236700815496) (lf 136351656640566) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792429613) (lf 9002650693891923230728) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1225023082331226124) (lf 963859941058854942) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134702591025331) (lf 109961766567966) (lf 134702591025331) (lf 134702591025331)) (node (lf 1080987069898653896) (lf 117661435084876) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16309182643) (lf 8781713103371979554824) (lf 16309182643) (lf 16309182643))) (node (node (lf 221195) (lf 900819991971561526) (lf 221195) (lf 221195)) (node (lf 1116998273120780468) (lf 1116987273641574444) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827037) (lf 891797947497889800) (lf 1827037) (lf 1827037)) (node (lf 1007723) (lf 8781325797102559870990) (lf 1007723) (lf 1007723))) (node (node (lf 10847144912192639614982) (lf 963886874261880899) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559225) (lf 9298239972726016966702) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 828747553654112278) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 6493992586751244533782) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335443) (lf 3277113) (lf 8707745990788493377558) (lf 1335443)) (node (lf 1351817) (lf 1117024659922944112) (lf 1351817) (lf 1351817)) (node (lf 125908377215173) (lf 7822338320538517733428) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 936845489918836784) (lf 7449927751) (lf 7449927751))) (node (node (lf 3020005381) (lf 3473789) (lf 8707746009480191049784) (lf 3020005381)) (node (lf 3288719405) (lf 9150539909450900865052) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 8855446067257749012544) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 9076473698983914684424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670533) (lf 107213927071788) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 9150666011339979096094) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 16912449614) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205941) (lf 8781316788803793485836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399830) (lf 1116998271643877440) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056371) (lf 9297969756748374245422) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1130500272888872972) (lf 6241820701) (lf 6241820701)) (node (lf 8120967233) (lf 7674674275065304383502) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 9076590807967389319204) (lf 13221568645)) (node (lf 24741897609229) (lf 7895918118056491204636) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 9298239976024551850036) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175128777) (lf 1062957274601717828) (lf 16175128777) (lf 16175128777))) (node (node (lf 7527046286980775231620) (lf 918823944650850332) (lf 8707800059272789360708) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 8855211861385427648542) (lf 16174686381) (lf 16174686381)) (node (lf 61028331806791) (lf 13422411848) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080995317913796782) (lf 7231916385199915925512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447049751) (lf 1008901980485435427) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7822230229749414133804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 136353804124246) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538391) (lf 7674638245168773726220) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15033958558) (lf 13423370312) (lf 15033958558) (lf 15033958558)) (node (lf 12953559221) (lf 7896107279136445759534) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1130494775464869902) (lf 6510338079) (lf 6510338079)) (node (lf 3457297) (lf 9003083042754686468110) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 7305793449980110340134) (lf 4765048839)) (node (lf 103915460010125) (lf 7084360458003596869660) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416009) (lf 9298113876334496874550) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 8707493781512778776584) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739465) (lf 13087506460) (lf 1006739465) (lf 1006739465)) (node (lf 31339638579237) (lf 7527091324072197799966) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 136352864600136) (lf 7583965261) (lf 7583965261)) (node (lf 16175177937) (lf 8781532959386884407304) (lf 16175177937) (lf 16175177937))) (node (node (lf 188437) (lf 1008905283517022260) (lf 188437) (lf 188437)) (node (lf 8120705081) (lf 900814488709169196) (lf 8120705081) (lf 8120705081)) (node (lf 794697) (lf 1130484879457419272) (lf 794697) (lf 794697)) (node (lf 8121147449) (lf 5534689832924518449166) (lf 8121147449) (lf 8121147449))) (node (node (lf 11611185285) (lf 117658683621454) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 9150539919346505515054) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 828747553519894548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 8781478922788425629716) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490004103) (lf 3162479) (lf 7674728336952530599984) (lf 13490004103)) (node (lf 61026049810471) (lf 7527172387765978988572) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772246155) (lf 7822320312737077985344) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630434348) (lf 6493920521460625080328) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10134659219) (lf 1116982328389730334) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 9298077834343338311710) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 123158993305676) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867061) (lf 6051171644292049518604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269899) (lf 1008906383028650038) (lf 1269899) (lf 1269899)) (node (lf 516139) (lf 9150539918246993887276) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 1130533257969762312) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 6789140487533087719438) (lf 2072701) (lf 2072701))) (node (node (lf 15503581351) (lf 1117009268907638868) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1130500274499485732) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 8781397859094644441110) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 1138821) (lf 3506479) (lf 8707655918795945803798) (lf 1138821)) (node (lf 11879637157) (lf 14228676692) (lf 11879637157) (lf 11879637157)) (node (lf 1630403) (lf 100067638165556) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1071946881670430756) (lf 6778560549) (lf 6778560549))) (node (node (lf 80396297311661228071944203) (lf 3211639) (lf 8707755012281399296048) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 7822338307344378200092) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 7896125303430559924288) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 8707529810309797806088) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 10603749406) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 1116979577060179998) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 1117009263874179150) (lf 16309182611) (lf 16309182611)) (node (lf 112434528969722038816768052) (lf 7305550241306580729868) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478164998020038606860) (lf 12214362166) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564861) (lf 8855446056262632734764) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1130538755527983112) (lf 1728715) (lf 1728715)) (node (lf 1139548161054572732) (lf 6494001589552452780046) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 9076861016248450646038) (lf 1409359877)) (node (lf 828759099600830600) (lf 16107724912) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7822338331541218279556) (lf 12080234548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958119) (lf 1107982275759226928) (lf 1958119) (lf 1958119))) (node (node (lf 95118293049483) (lf 3211649) (lf 8781541992974418231352) (lf 95118293049483)) (node (lf 62126769446957) (lf 9150593952646429409308) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323533) (lf 9298239982621621616704) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368015970476) (lf 8707601867903835865096) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519248530) (lf 1116987276527599660) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107957927) (lf 138549069316126) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 9150593983432754987092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513108) (lf 6125057699778824273932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14966579351) (lf 13087801408) (lf 14966579351) (lf 14966579351)) (node (lf 1548349) (lf 100067235512366) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 891797947766325260) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 7674728318260832927758) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 8707745998485074772004) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 7895981168451274506268) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 9150449851752004452406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175112393) (lf 1062963871671484496) (lf 16175112393) (lf 16175112393))) (node (node (lf 5301985295) (lf 954852741669879836) (lf 9076861041537218084932) (lf 5301985295)) (node (lf 3691421747) (lf 783713201815928862) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 116561655005256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211053) (lf 9002803816279254106120) (lf 7584211053) (lf 7584211053))) (node (node (lf 118208171532423) (lf 1116999921649516590) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 9298276029010826690656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805995245751) (lf 8707691942095406694412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368227) (lf 1008918477656555596) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 9150503890549486485550) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 882790748645785614) (lf 15101321375) (lf 15101321375)) (node (lf 3424537) (lf 6493992585651732906004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 8707755006783841157158) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 8264952078723155656732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 9150593966940080570422) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023324234301610) (lf 6493893499862860808200) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219407) (lf 819744752982736926) (lf 5436219407) (lf 5436219407)) (node (lf 64325255864341) (lf 9150449838557864919070) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 8265096220299510841420) (lf 132505178579145) (lf 132505178579145)) (node (lf 1990771) (lf 8781541966586139164680) (lf 1990771) (lf 1990771))) (node (node (lf 172041) (lf 1116999922052169780) (lf 172041) (lf 172041)) (node (lf 12953526455) (lf 7822338316140471222316) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1130494775062216712) (lf 761931) (lf 761931)) (node (lf 16712130805) (lf 8781316789903305113614) (lf 16712130805) (lf 16712130805))) (node (node (lf 125906229502117) (lf 136352529055822) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 9298122879135705120814) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1062934734143586324) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 9076680871163843870740) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 7231952421693516349462) (lf 1138823)) (node (lf 11879637129) (lf 1117015863829921888) (lf 11879637129) (lf 11879637129)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876133) (lf 936839992360697894) (lf 1876133) (lf 1876133))) (node (node (lf 11476787339) (lf 3449251) (lf 8707800048277673082928) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 9150503880653881835548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827885064449117683724) (lf 1116998268757852224) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823949) (lf 6493929528659879837704) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3557007381) (lf 810742501865848876) (lf 3557007381) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 116558836432926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704818709) (lf 1080987063388209230) (lf 5704818709) (lf 5704818709)) (node (lf 136905641320629) (lf 5534689831825006821388) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12684861581) (lf 918839888039215168) (lf 12684861581) (lf 12684861581)) (node (lf 2056381) (lf 9150666019036560490540) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1130484879725854732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389599329) (lf 7305703364793423233038) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 11611234443) (lf 16644595832) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 9298113875234985246772) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1062950677531951160) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 878296495806578716) (lf 9076734934150581715000) (lf 112710479093893)) (node (lf 11879702701) (lf 9298239962830412316700) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132676) (lf 138551351017536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076637231) (lf 6789149491433807593480) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 7895990184446622285868) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 131955623329876) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 7674584201973245181964) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12953313437) (lf 954873083104755784) (lf 12953313437) (lf 12953313437)) (node (lf 8389140541) (lf 8265006131814288850990) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1071941932861472780) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 7674737325460087685134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 6789194543922755797030) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 94568469331996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 8265060179407863906358) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876169) (lf 5534653800828964536328) (lf 1876169) (lf 1876169))) (node (node (lf 96217938911367) (lf 1116982328255512604) (lf 9076734941847163109446) (lf 96217938911367)) (node (lf 12148170899) (lf 9150368773764572102686) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 9150593976835685220424) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194641) (lf 7674674271766769500168) (lf 7584194641) (lf 7584194641))) (node (node (lf 963857191810515078) (lf 13087653934) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 7822284272944942678060) (lf 66524279136309) (lf 66524279136309)) (node (lf 712789) (lf 136355548954736) (lf 712789) (lf 712789)) (node (lf 1117028513516011702) (lf 8707745985290935238668) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 29140078338053) (lf 1117004870861127756) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091037) (lf 1008901980485697582) (lf 16980091037) (lf 16980091037)) (node (lf 794705) (lf 1071941932995690510) (lf 794705) (lf 794705)) (node (lf 3473693) (lf 6789194534027151147028) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 7231952435987167510576) (lf 13355901063)) (node (lf 1433647) (lf 8264961085922410414108) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 9298239977124063477814) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 7674485120582419595272) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5436219401) (lf 918823944785068062) (lf 5436219401) (lf 5436219401)) (node (lf 93091568025198314593337364) (lf 7896107270340352737310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131955422757064) (lf 116561923440716) (lf 131955422757064) (lf 131955422757064)) (node (lf 16443662547) (lf 8781587002582412951560) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 12080144436) (lf 237595) (lf 237595)) (node (lf 136902151184565) (lf 112161729380396) (lf 136902151184565) (lf 136902151184565)) (node (lf 680011) (lf 1130504670667014152) (lf 680011) (lf 680011)) (node (lf 136905708437688) (lf 6789077437138304417806) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 30239724199943) (lf 1335374) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806208975238779568176) (lf 9298167915131978907694) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 792718756635082774) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 9003074038853966594068) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 9076626829067826954262) (lf 1204363)) (node (lf 11879620745) (lf 15033720928) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115943859833552900) (lf 7822320306140008218676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1130504673351368752) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3391869) (lf 9076870037741356564528) (lf 1155085)) (node (lf 8781505959233624260750) (lf 10469621788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 116561118134336) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 7674521149379438624776) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525670547) (lf 918828892922937388) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 9150593953745941037086) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 16107044942) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 7231790286609372577804) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 1008911880586788928) (lf 1302559) (lf 1302559)) (node (lf 2056383) (lf 136350985551916) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 747682759690207244) (lf 6510321693) (lf 6510321693)) (node (lf 8389402689) (lf 9076590795872761413646) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 7305703376888051138596) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 6346391615862070296604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 9150593965840568942644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 891820488761327684) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095354028164) (lf 819744752848519196) (lf 8781541999571487998020) (lf 918820095354028164)) (node (lf 16174686383) (lf 138548935098396) (lf 16174686383) (lf 16174686383)) (node (lf 8707854107422429315212) (lf 963880277192065096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 9002758780282980319240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838725143) (lf 900827139535339566) (lf 5838725143) (lf 5838725143)) (node (lf 100617327796375) (lf 95669054717996) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 9150593984532266614870) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 6789194529629104635916) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12886196380) (lf 1117002671837872200) (lf 12886196380) (lf 12886196380)) (node (lf 4094009373) (lf 105564793733166) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1130485979371716622) (lf 16980353181) (lf 16980353181)) (node (lf 3162383) (lf 9076734911060837531662) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 9076590809066900946982) (lf 4764852231)) (node (lf 130303739125901) (lf 8264925057125391384604) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436416069) (lf 8265096208204882935862) (lf 5436416069) (lf 5436416069)) (node (lf 2040009) (lf 7231754255613330292744) (lf 2040009) (lf 2040009))) (node (node (lf 95668115988618) (lf 1135014318951071772) (lf 95668115988618) (lf 95668115988618)) (node (lf 16308920467) (lf 9150395795362336374814) (lf 16308920467) (lf 16308920467)) (node (lf 7583965263) (lf 9298239987019668127816) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107217) (lf 7305793433487435923464) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551422750854) (lf 954862087988478004) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 9150449846254446313516) (lf 4362543157) (lf 4362543157)) (node (lf 794709) (lf 698136016694919176) (lf 794709) (lf 794709)) (node (lf 2039929) (lf 8781587004781436207116) (lf 2039929) (lf 2039929))) (node (node (lf 10773348927598900822020) (lf 13690830915) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 11677581358) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 1130493676355878932) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 7231952420594004721684) (lf 3408159) (lf 3408159)))) (node (node (node (lf 73735) (lf 3309923) (lf 9002839867066505691184) (lf 73735)) (node (lf 61026184060967) (lf 7896071240443822080028) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 138550679928886) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 9076437670186895654920) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023082331226120) (lf 963857187447791646) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 99517816152213) (lf 7896125284738862252062) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8855446073854818779212) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 9003074032256896827400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286299) (lf 100066497511478) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 1135001672419491884) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1130512367248523272) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 9076473702282449567758) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120685952352403462) (lf 1080980469741125716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559217) (lf 131953073193006) (lf 12953559217) (lf 12953559217)) (node (lf 1990851) (lf 1062934734277804054) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 7305649325995941199894) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 9076680872263355498518) (lf 1597587)) (node (lf 12416589961) (lf 1117024662070427760) (lf 12416589961) (lf 12416589961)) (node (lf 117111478853765) (lf 8265060178308352278580) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1062946279485440048) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020136461) (lf 3506557) (lf 8781532985775163473976) (lf 3020136461)) (node (lf 62125695688749) (lf 9298113862040845713436) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871693) (lf 9150593972437638709312) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 6125057697579801018376) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136348821) (lf 954857689941966892) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258023) (lf 9298239963929923944478) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 8265105231896812109908) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641074869) (lf 6493929530858903093260) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777399822) (lf 1116999922857476160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 828739301008433164) (lf 8389369933) (lf 8389369933)) (node (lf 7584096321) (lf 8707691943194918322190) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 7305739405685070168100) (lf 10000375941)) (node (lf 26941055082509) (lf 86871887822876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 131953475846196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1974503) (lf 1130533261996294212) (lf 1974503) (lf 1974503))) (node (node (lf 918828892453707908) (lf 918820090991370268) (lf 8781587035567761784900) (lf 918828892453707908)) (node (lf 132504104607917) (lf 9297933719155262193694) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523106831) (lf 8265096218100487585864) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268718) (lf 7305703361494888349704) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 100615985488019) (lf 1008901984982138926) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 8264952087519248678956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 138552827412566) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775538359) (lf 8707655913298387664908) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15033958556) (lf 112161125417036) (lf 15033958556) (lf 15033958556)) (node (lf 12953559213) (lf 9150485876150976970798) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 792718756098211854) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 6493929535256949604372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 7674728331454972461094) (lf 9597689991)) (node (lf 130304812884133) (lf 7379508363183486566428) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101424440460528091144) (lf 116560447045686) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726091) (lf 9076428662987640897544) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288457229) (lf 774708756708950046) (lf 3288457229) (lf 3288457229)) (node (lf 29140480991253) (lf 8264961087021922041886) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223433) (lf 138551887888456) (lf 6510223433) (lf 6510223433)) (node (lf 16175177905) (lf 9002893888271801679880) (lf 16175177905) (lf 16175177905))) (node (node (lf 3825393673) (lf 1008905279020490804) (lf 3825393673) (lf 3825393673)) (node (lf 11511308769138242404404) (lf 7822320301741961707564) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 991329) (lf 698140414741495816) (lf 991329) (lf 991329)) (node (lf 991349) (lf 6051198666989325418510) (lf 991349) (lf 991349))) (node (node (lf 15369347237) (lf 117653516173379) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 9298113871936450363438) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 828743703551475732) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 9002839851673342902292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13490004101) (lf 3285391) (lf 8707746005082144538672) (lf 13490004101)) (node (lf 61026049777679) (lf 900805692616146972) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 7896107289032050409536) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824881924623227781164) (lf 6789068426640514777096) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013707411) (lf 1116999920575774750) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 112160789856286) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 9150666036628746534988) (lf 16309199059) (lf 16309199059)) (node (lf 66528305913909) (lf 6124958620587021942796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286173) (lf 1116992774085738550) (lf 1286173) (lf 1286173)) (node (lf 1007679) (lf 9298113870836938735660) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 1071941932593037320) (lf 1827027) (lf 1827027)) (node (lf 8389566573) (lf 7231862345302922264590) (lf 8389566573) (lf 8389566573))) (node (node (lf 12282290311) (lf 1135023665269669972) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 7084369478396991160372) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1130504672546062372) (lf 7315693637) (lf 7315693637)) (node (lf 3522861) (lf 6789194535126662774806) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 1204357) (lf 3178801) (lf 8781442895090918227990) (lf 1204357)) (node (lf 12416508069) (lf 14362001475) (lf 12416508069) (lf 12416508069)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 1130537657895387172) (lf 1941733) (lf 1941733))) (node (node (lf 9597722763) (lf 3252619) (lf 8781541988576371720240) (lf 9597722763)) (node (lf 105015105872015) (lf 7896125283639350624284) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 9150503900445091135552) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 8781316786604770230280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 10603839518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 14227767374) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187076642734132) (lf 7674485122781442850828) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85837127663780156267462668) (lf 13087719478) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 9150593961442522431532) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 698136016963354636) (lf 2056403) (lf 2056403)) (node (lf 1139548160517701820) (lf 7674593210272011567118) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 9076870023447705403414) (lf 2483101701)) (node (lf 1400875) (lf 1135043456478969976) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 7896161325630509187124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023655) (lf 882806692436803640) (lf 2023655) (lf 2023655))) (node (node (lf 112710479093899) (lf 3277185) (lf 9076689898154307928120) (lf 112710479093899)) (node (lf 7583703085) (lf 9298167905236374257692) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 131954281152576) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 9002749773083725561864) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087049461892) (lf 1116999921515298860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957911) (lf 7084333445201925619756) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 123159530176596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618513076) (lf 6493992581253686394892) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12819095695) (lf 918844288233209928) (lf 12819095695) (lf 12819095695)) (node (lf 4362575925) (lf 7379562416274619760686) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 936833944040112140) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 8707745986390446866446) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 7674737337554715590692) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 8264916049926136627228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 105565330604086) (lf 1646665) (lf 1646665)) (node (lf 1974501) (lf 1071986464089030764) (lf 1974501) (lf 1974501))) (node (node (lf 43433863667727) (lf 963859940924637212) (lf 8707800060372300988486) (lf 43433863667727)) (node (lf 3691405331) (lf 7895990176750040891422) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929432590) (lf 8265105225299742343240) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946225) (lf 9076590792574226530312) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782210711) (lf 1135014320159031342) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 100067101294636) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 136354475212896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805189939383) (lf 9076626823570268815372) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400995) (lf 1008918479804039244) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 112161863598126) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 891797947900542990) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 7674584206371291693076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 9002902911963730853926) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 9150395794262824747036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 9298167919530025418806) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 6789041405042750504968) (lf 1941613) (lf 1941613))) (node (node (lf 3288440841) (lf 864780749256523806) (lf 3288440841) (lf 3288440841)) (node (lf 64324987297813) (lf 105563719991326) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 8855392030659290234956) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986913395) (lf 9002902895471056437256) (lf 7986913395) (lf 7986913395))) (node (node (lf 466965) (lf 1135006073083625524) (lf 466965) (lf 466965)) (node (lf 136902151184567) (lf 7896125292435443646508) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007709) (lf 792718755695558664) (lf 1007709) (lf 1007709)) (node (lf 136905775554745) (lf 6051207674188580175886) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125906229436549) (lf 138549404860494) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 117659421818926) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1071941933398343700) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 7674737328758622568468) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 7305739397988488773654) (lf 1204359)) (node (lf 1450151) (lf 1135030262339436640) (lf 1450151) (lf 1450151)) (node (lf 55531042086981) (lf 9150449850652492824628) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 1062940781927301158) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3187075) (lf 8781587024572645507120) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 9298077833243826683932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 12885540928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 6789077433839769534472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704491029) (lf 864785697394393132) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424645268) (lf 8265105202209998159902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7852433429) (lf 1117015860944044110) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 6051198665889813790732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14832345229) (lf 105564055650368) (lf 14832345229) (lf 14832345229)) (node (lf 1564851) (lf 9298239971626505338924) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 698140415009931276) (lf 1810525) (lf 1810525)) (node (lf 8389599297) (lf 7674638246268285353998) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 7674593222366639472676) (lf 2483200005)) (node (lf 15772000427) (lf 16912769148) (lf 15772000427) (lf 15772000427)) (node (lf 47834058006599) (lf 116560312827956) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 1130534360702631992) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 783715955829489692) (lf 9076861034940148318264) (lf 112711552835717)) (node (lf 106114751783085) (lf 131951865233436) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 918844280381472840) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666798638) (lf 7231871349203642138632) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2080563219) (lf 11543273516) (lf 2080563219) (lf 2080563219)) (node (lf 101717107859607) (lf 8264925065921484406828) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667591) (lf 9298276022413756923988) (lf 7986667591) (lf 7986667591)) (node (lf 9298276040562678857908) (lf 8707601870102859120652) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15100797085) (lf 1080973872671359048) (lf 15100797085) (lf 15100797085)) (node (lf 4094074925) (lf 8855301942174068244526) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 698139315632504846) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 9076689875064563744782) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 7231916401692590342182) (lf 2617319431)) (node (lf 97318390292621) (lf 7527055294175667142684) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416071) (lf 112162400469046) (lf 5436416071) (lf 5436416071)) (node (lf 16712081609) (lf 6051162634893771505672) (lf 16712081609) (lf 16712081609))) (node (node (lf 783713206178758790) (lf 1116999920441557020) (lf 9003074066341757288518) (lf 783713206178758790)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 9298167929425630068808) (lf 5436465229) (lf 5436465229)) (node (lf 7584194609) (lf 8707691939896383438856) (lf 7584194609) (lf 7584194609))) (node (node (lf 963870386419851410) (lf 819754099167117364) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543159) (lf 7896071249239915102252) (lf 4362543159) (lf 4362543159)) (node (lf 794711) (lf 138554572243056) (lf 794711) (lf 794711)) (node (lf 9150697582724241866934) (lf 7674737324360576057356) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 55528894341157) (lf 1135019264605519939) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 1080959575597367342) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 1130534357884059662) (lf 15101321425) (lf 15101321425)) (node (lf 3490077) (lf 7231916391796985692180) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 7305739412282139934768) (lf 13356032135)) (node (lf 26941189349415) (lf 9150404801462079504412) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490495625) (lf 131953610063926) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 8707502788712033533960) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225005487863463944) (lf 918821190502998046) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 93091568025198314593222676) (lf 8855337962174994251806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131956429430988) (lf 8855401037858544992332) (lf 131956429430988) (lf 131956429430988)) (node (lf 16443662515) (lf 9002947931467330224136) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 13087703092) (lf 253979) (lf 253979)) (node (lf 16711622837) (lf 1008900880974069804) (lf 16711622837) (lf 16711622837)) (node (lf 1007691) (lf 882790748243132424) (lf 1007691) (lf 1007691)) (node (lf 1024123) (lf 7305586271203111387150) (lf 1024123) (lf 1024123))) (node (node (lf 56628540203047) (lf 639043) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575609) (lf 123156980039726) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 792716006044074006) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 9076861015148939018260) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 7305793441184017317910) (lf 1335435)) (node (lf 1450149) (lf 15033172035) (lf 1450149) (lf 1450149)) (node (lf 117111747322053) (lf 8265042163909842763828) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 882802294390292528) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020005387) (lf 3416479) (lf 7305793459875714990136) (lf 3020005387)) (node (lf 1450033) (lf 8265096193911231774748) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 9150548936441364922432) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 8707538817509052563464) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283283) (lf 918841537910636588) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 9298167906335885885470) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 1135043453861691470) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028021) (lf 7674512144379207122956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551816850382935736334) (lf 1080969474624847936) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466539) (lf 138550008840236) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 792718755963994124) (lf 6241820749) (lf 6241820749)) (node (lf 8121098337) (lf 7231952417295469838350) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 7674638258362913259556) (lf 10000343173)) (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 9298167918430513791028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 900809546141335580) (lf 9002902928456405270596) (lf 918828891447050372)) (node (lf 132504104607919) (lf 7379472335485979164702) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898083468) (lf 1080973869248528456) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436268774) (lf 9076545756577952743432) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5838921751) (lf 918841538044854318) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418967) (lf 7379508371979579588652) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 123159664394326) (lf 65426780905495) (lf 65426780905495)) (node (lf 113038991888536552793096246) (lf 7231916387398939181068) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15033680028) (lf 1135017068199903304) (lf 15033680028) (lf 15033680028)) (node (lf 8389107757) (lf 7527172397661583638574) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 738675560569667598) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 8781713106670514438158) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617434119) (lf 3539277) (lf 7231952430489609371686) (lf 2617434119)) (node (lf 97318390243469) (lf 9150368772665060474908) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 8855392018564662329398) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664420122824) (lf 7305541231908302716936) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 95668115988614) (lf 10940022812) (lf 95668115988614) (lf 95668115988614)) (node (lf 8929043885775664726162) (lf 9297969747952281223198) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 131954818023496) (lf 5436448841) (lf 5436448841)) (node (lf 16175194321) (lf 7674728314962298044424) (lf 16175194321) (lf 16175194321))) (node (node (lf 1543675913) (lf 963869287243235380) (lf 1543675913) (lf 1543675913)) (node (lf 66524816023605) (lf 105564659515436) (lf 66524816023605) (lf 66524816023605)) (node (lf 696393) (lf 1130481580922486792) (lf 696393) (lf 696393)) (node (lf 8121147509) (lf 9002947933666353479692) (lf 8121147509) (lf 8121147509))) (node (node (lf 88255274414894044026257412) (lf 13691805772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 7896161322331974303790) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 747682760227078164) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 7305739396888977145876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 73733) (lf 3244397) (lf 9076626843361478115376) (lf 73733)) (node (lf 61026184060943) (lf 9150449837458353291292) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 7527172407557188288576) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630956) (lf 5534689829625983565832) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1225023082331209736) (lf 1080953531370700830) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702322573461) (lf 8265060166213724373022) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 9150593979034708475980) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 9076861008551869251592) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 954863187500105782) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 11543363628) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 936833943771676680) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 6125057700878335901710) (lf 2056435) (lf 2056435))) (node (node (lf 12282355879) (lf 1080980471888609364) (lf 12282355879) (lf 12282355879)) (node (lf 12953526449) (lf 9298276001523035996206) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 747687708499165220) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 7674584207470803320854) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7674737329858134196246) (lf 7158066364012550996100)) (node (lf 1515697) (lf 1135039058432458864) (lf 1515697) (lf 1515697)) (node (lf 125908377247941) (lf 112162266251316) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 1130533260654116912) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167620109) (lf 3539325) (lf 9076680890955053170744) (lf 5167620109)) (node (lf 4362477615) (lf 116558702215196) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323589) (lf 9298167925027583557696) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 6493992579054663139336) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283269) (lf 1008900885470511148) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 131951999451166) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 9150548947436481200212) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 6789077436038792790028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572064459407374) (lf 1135012670153392192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 819750794927980590) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 828747552983023628) (lf 6241755165) (lf 6241755165)) (node (lf 1729450434148171840) (lf 8781478919489890746382) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 7674674287159932289060) (lf 11074117765)) (node (lf 59926672416805) (lf 6420241642551826022428) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 136351522422836) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16711999689) (lf 1071964473856475204) (lf 16711999689) (lf 16711999689))) (node (node (lf 1171471) (lf 918841536836894748) (lf 9002947964452679057476) (lf 1171471)) (node (lf 16174817457) (lf 94568603549726) (lf 16174817457) (lf 16174817457)) (node (lf 61028331806735) (lf 8855392028460266979400) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436235950) (lf 7674638242969750470664) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118208171532435) (lf 1008901980485607470) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 9297969755648862617644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 9150666047623862812768) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775440087) (lf 9002803818478277361676) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 303139) (lf 112155421147203) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 9298059828740921819182) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 792711607997562894) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 6789077440436839301140) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 8707745999584586399782) (lf 10134560903)) (node (lf 130303739076749) (lf 7527082315773431414812) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 8265105215404137693238) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 5460875831733246869512) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435940877) (lf 878296495940796446) (lf 5435940877) (lf 5435940877)) (node (lf 64324987412517) (lf 8855256897381701435422) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 1008918473160114252) (lf 7583965257) (lf 7583965257)) (node (lf 132507057660081) (lf 9076680864566774104072) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 188425) (lf 1080962877555081268) (lf 188425) (lf 188425)) (node (lf 106115288719541) (lf 8855337969871575646252) (lf 106115288719541) (lf 106115288719541)) (node (lf 991305) (lf 1130485978969063432) (lf 991305) (lf 991305)) (node (lf 8121131065) (lf 6493920524759159963662) (lf 8121131065) (lf 8121131065))) (node (node (lf 12148056197) (lf 131952334995534) (lf 12148056197) (lf 12148056197)) (node (lf 12953575599) (lf 116559910174766) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1130504671472320532) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109960357789828) (lf 3482023) (lf 8781532981377116962864) (lf 109960357789828)) (node (lf 91276186993368266130636814) (lf 7822320292945868685340) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 8855337980866691924032) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 7231790284410349322248) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 1134996726899245086) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 963857187447881758) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 131955086458956) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 6493893502061884063756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020865789331144716) (lf 1116999922186387510) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 417835) (lf 116559775957036) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1130534357481406472) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 7305649321597894688782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 1135023662652096579) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 7822239241346715402292) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 882795697320525860) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 7231916392896497319958) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p33209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467c3f5523b87120a2a91cc03500fd48a6201804124510bc617c82f1074548b632c8678a3ef48b479680e723ed48b69168f8101c247da91bc189036948b691691f8a46b068406852338bd617b400f523187fa10d429691748a6f0ff418f8537240e48be8f88846a45b06848d8522b880a181c0208461245312a42135227894e126c2c652198c164862912c5390b1947de81b821f23ed488e13680d2a443062401e80b48c3f014430f521f8dde0e8a448c6d3239d222e413888a90e7224443985daa43b147c17e872a849f00f40c48089049e02ca90dc65b0d4548662308656a42f1b4c31286baa42b14b4909c31102a148463699146a41f1bac3a551e9a3d21a7a906c7bd0fa9482e11983a28a9700a42a552098382188418f81f2a40f070431181f2a40b06847c05203843e40da900c27303e147fe1fe81c10c4607cc21a83110a5a1d3a8fec26d01b147ee42391f103e147e60af8ff6a3ef05a481f51f5831200f405e461f87fa187c2978434a3e720e442151f190da1fc28f7c57f095947b62f786c0a3d709d40f851e98bde1c922a5c3fb0c02142c20945498a9215f42a5514580de45128f3c4fb0a8d479637586150bf121c62018870a3c700f40c491b6a3c30fdc0da45378c3e14dc21a4343834a471a1a0c341071e0d0a8efc0350ea1477600380030295476e001814ca3b31bac3b3874e887b101421e430f80d21102185c30f070e0c2a8ebc3e3027a007c11880cb05152cfe235860b0cad054e1d683a707522cfa0a7c153001e053a397c0fb02411ca637f86fb15351a9e39785e10e511a9635385df0d49475644d87f990fe1fe23fec8350ff9474e1148280a3a318640f445178a2e16328e7c65b0d7147363758726a3971bac30a8726a3930f8c19d51c781f605328e2c5dd0bbe1ae28e1c4d5018a1aac7d94cdf89aa138426d8cdea383028454441d3837e00ac12181d2a37f03ec09351bd823a0c228ddc087019d1d4604380b68e9b1d342f48750a33b0e0c8ce889289270f7c2494817911a205a8dcc26304d608b405a51b7810e02d28dac17b02ea02d28d9c4fd0de922064488880a363021c06851af838e08b400f51ad802217e28d5c62308670ff421951a987fa016c21a51a78fca220e43e8882a34b0b2c1d151a3808a048a8d0c1c50c6217e2443c38b0b1920264438808a33f223c4035173801e45ca718c22b051537a671882e11bd121864468860a33b228440e519b837e44a40eb441187f610428ccc02b00663c52218c3fd086121064478840a32f15ec2c584aea32b06fc0e9519380be01fa8c8c6250cad463e3bb86ed0b1946363908784817b03ec09140b98172001405e518b89b203ca8c4c5ab082e12ba8c3c16f07b204cc0cd518582de0f6c063819ca3071c7c38785f8892708ac1578290891b12342b28492a303350c3c58d46a2ff32846a187931a911e1e2d8878682571dd43c287870dd6183c2fc4125824a001c09547a7808a10923d2c0010f4e1e928bec66108f945ee0458499016d111603684448f8b22343e24445880a150431984448a37182c21145158a2a146c2c65179877e06da8bbc1a122eb05348b9c01501a145c60dd85a9036945be16983a2a2db1014232862908852dae165833c951b068406780150299292e5b58a8d0142292a40dc87d103545ae20181c3008e007a8b4c4fb0b19459e230915a90f7223c43d4dcf9b9e37342c6516588be455a8b1c619008e109a41ec86d107945860d0814b002a033a3f0c8910fc1457e0d080d4a2bb11948adc62922ad452607e83a28fd306848a447ab8f561fa2049c17b0125218e43e8862a2b3023c068443f880a10fa8abc405088145563178637051945162029144a2a7076c00f5151972a1e345cb514f87be0fe28a6c4c322971eb43ec514981a200540a551478cb61ada8a2c6370881080e0e28202a2870eec1fc51418202052a89fc0fb029544f611582ad052144ee08d8115003d44e60be81b6a26f08ac14851358b56148a899c405088944c62028637088944be2d284e3095d2166450885890ef221c43b48118dd61c923d8c7b1102144b62d383c710b71dd43c34839912220e23d6c7ad10b51fde44b87f6a2570acc1fc5129907a21b43f35127877a4422892c80f111a1f2a891c17702f60342890c65b0d412266407888d1131447e24b858ca23b08ac146511b8c4e195a88cc22b0d36077413151178bba1d2a88ac5e90bde1ada889c5dd0bbe1ada888d0dd1139443e316874aa21b0d141cb8294a217071c0e483a2a21308ac13351078fd6223c41b4b5f85520a8c5af510588f21632881c389051944063ba83cb0d3a1e2287fc06501a143f63d687bb01e51f2641587bd912e1f223d7c7af0f7943ee1e1822b055a076487c84a504c543e60ec83c304c143de176882b101b225c40650f5880e10242c650f3876e168486d50f180da1102877c66f049543b616590eb84560f0c1d150e982da16840c150e7858a0c8a438c61508511afe3ef86bd911e1faa06bc6bd0bce1afa06ac0d5001a035a419c7b110651e8e3d188710bb5200e43f88028fff22843ff50e589f6149244ac8971129438e41487d391421f4a3edc86f0fb543861c3833ca1bf0f0c13150dd8f5e1f3a86dc16d013a061486cc0f321af1f2444b87b89eab3d4c79d86c71ea92dae04e809f16d54356332839d0b19) (ReplayFast.packedGroup 6 0x3d9a1a1c6231ef21104792831103e646443f88847086a1b4426984cf02ce153469f8cfd1eba34a41a185ab0ba53f0e0729035206212f47f891911fe60c440a880fb02ce3f0a932c5a30a45436e02990daa3ff168c2c64ff1897a4992792c15101f6059c7ae405584260152453c117020d01564538f2500aa49347bf8f770c463d9c02b82231ef649ac40c4055914e3c942208221044647fc25e8ff100aa4466072902880ab015488c9265206147fe92691fea45f07cc9178434a4d71fc4423851ca4d30e141a2523f80763fd63058426914f088c2208f25114e3fd40b0923e914f229c933c03b24a13fc602a8ff122323fca932c31523212e7e5e5813b173d498e2be85d2a4c3189c3b291f0a4bf47cc21a4cb58a6232d2453d24d114d49763ee8570a4b3147c438524d80c610fa91fc44f20793fd62278ff4a40b11e4049510d87c644327bec39706893c9602f91931efa10fc01b84410442084c1118f25240a12f47e181671ef548167bf91ff81ca40d2792c2132326017c003815106223df421f8035088247fc8c88f251eed47fe7bf80df1e553df602f843f232600d401d84411efa08848f24f7d9efe11247be51e581ca037c7934f2581ca037c793820d1e4946468d5918da45e481a8b0c6070cad44663118273151b2a348d550ef8c22109a7e1d25b1f8a3d747e190dba4ba188c1398a8ca1ab44543a45041a22646427e3c625228d2a3642487f303e1229e22a844f2081228631b8442912f016c8ff488f876a436a446c03d2499222630d8fc690ff157c91f487d80ca458243ac06515191fa603287e890df1de486a486d876e43ba435c40324b121a6363920490cf100c8f2453780b614da40cc05b103121963ba918c830705b40c1419782de065a0cec16f03391dfe3b7877e83a306fc0e841d7837e075a0eac1bf03a906160b68184830f05b40c3417f82da05fa0c0c16d030110561fd8414833f05bc0cf419b82de066a0ccc16f033107d60e081f4886b0ff421a41f1838207c241ac2ad223110de1fe84368fbb20d43ee47d1906a1f423dfc8350f7d215643788548f5321b43d4484790da211a429c87f10a51eee43f87ba90972234425480f911a203a40fc897103d1e8644b87a0909f225c42748219142208207cc8a101f10216450808490272284409485f90fa229a412c87d111113e644784f88003223c00045db90ea176a2b8c86b0ae1208e4348570904321942b8481f90ce15c227cc85f09f10e0e41283828f8320841c147b390460e0a3d0c81f070503e63e080f8810b1ecc04240018f4200023d4c7a900014976311805b097a10ca903c05b240d187e229861e861f101418751d1838647428d9c7772365074e2ff81d2a357016c8d55199805e46628bec40722f91e1e3ba8786a30b17048c247a788061e9a28dc4030a35041e0bc81068deb1ddc37a4235838e08d223ec40708f9064e0ba819283d3070c0f4442588061092215c403085519963bc86648f0b1dd43c247838eea1e0a3c0c7750f01110e202844285af072416b45078812141a0d5c17703551e263ba8788884f100c21344238806108a2a0c6330a81458e2019162a20316c4880525b80aa016c7bb52598942109a92bc4fb0a8540de02f9036a4ab0ccc8ec426b85ee0e8a132c265071209aa929c63322ad4946031807ea49f018c8ab524d8312492e0908015016549263179156a48f196c34f4339867248a60d1814aa1db1844914482787c643b23e7c7cf070621bc41247f3904e1fca918c037232548b619283a2a44b017403f5177800a034a878c05f22ed1d9e3b390f08f931f241f6451d87fa491a28bc51d0a2d48760e0827d03e1104e1fd841283e707040f951fb878e0e8a7e3c1c11f8e09f48fd51eb831204828ebc1c123d544c60349132a1e31bac30a921ca08f19742c6503f84aa0e8a7fbc06f22613a8e1b581bc8fd71df46a54441a07e18a420287eb088e3fdc2208ea2a08714f49124ff7a07e18a420287eb088e057c8788ff68a8310140368541088519a633487008883018c220503fa08e3a8c11190471d4640fc8eb9042a4330fa40da5047a08e114c3f547b5911e1ed2902c2410bfa121c9165043a086411a901c44700fd410e3f584470896410c22990371d4547e60d0814ca06f00ec03f481d914220741c14f818c5248623f5c7eb206e088c3f58ea3206e47e4901806501c23e02900c1c1240147e68fc8ea2a3ef02c409151f18dd61d2281bd037207e475e02f81611fed40de81f81691d4540be303865b0da61a8a7e3c61b098210ca796c3c70609206618a92068fd747dc751924523ee3a8c1119047207e49247fb83fd0426088481790370382016c31191f100fe19543298fc70fd610d4423886d0fe2481c0f8831104e6481489f47eb8a5a40bc02d80fb02a20c4490387f3104e21248d587eb111e20648e390370ec606847c080c501ba3cb40c4872f05b20d741548a1b143a475c5f84fc7a07e059c7e351f18c46016c0e08005000e00d479680dd1f020684067814b246209b418891f1108d492602c83fd042640bc3118315240e1fcc4138849248f14c421a5245880a18a4234844091171cdc44587f28a571d0c1a045278a4e15d42955243806e01fa920c3bd04c110a62018428a47f188c02d83fd06a6154c903922f086947c68f881f4a47b16142bf8542a33f)) (q (ReplayFast.packedGroup 6 0xe2c1ce82670b1615ec9a1891508d612ca9a1c175013e22aa9a0c46122ad4cfe1c5839d04ce070c7008da9047a05d4455858b0af6102c25a933d813e24528fec38b073a099c99d8e0f1b5205ec0bb8403080a38ec721802d0c46016c99e8e01047a18148ca91fd0fbd4cf610d80e71af147f635e920103e247f46e5533b8b1605e42bd817b038a007c20184b5267636a499e820b1c014cf60ba823d26794cee2bd858b080612d499c857b0b16100c25a823f122e4cec6d18481267e369a99dc175047e4cea99fc6d70d9e248a99cc1752672090499ec9172677027c456533984163642485c17902f6242c484801ea66f08fc6c853358072010c6a98d8902c6081c6cf5333826a0662432c5ad078e2192346c0a303091a06340868d0bf14cc6265859101460614955931ca65f18443078520a65b171c3a181470a8d4cae1e685b5260e216c384931aa6531de4330858ca64f071c0e2828aa64b165495b5323827e051400f430389f6148a149c30305254c861188290a63f100c20384aca63b164496a531b8d1619fc2fc53198bd21774395531788e618a489953158b2a4c42989c19324b212c2126c5850afe151a124c24d06ee0922985c2b526154c461da809d0309486e36a921aa61f16bc38a9306a61b08fc177530b83ee0a3a984c65d08f94c1e1e68784a60b412c2c652db8b6a4b6a981c3a905324c0a149c61703d10a3e1498391051d4c0e114824aa603199c42d52ff8d2212b297ec1f706814bee42987d8a5f3169c42d52f78ffe09fa97ac6ff05d94bce2818106a5e30f0442d52ef8aea151a976c29d045219c4051824a91431504450833ca5d70f741d152e98f0a216c948c60f25221a8a94cc6f125314b9e9728280902b1e8440a8320a5cb1f6c40252e383ee0a32970c6170c261e2296fc229053a092a96ec6750b3a1dfa96dc3cd10b54b661bf823905d54b5e1bc82eca5ab11d424747a98e2e1e122edc7a90bb54b4e34786830bf14b161e592c4a5a3076418252cf8e2a4b2a966c57f09654b2e1e592c98b4e1e120cfc3d90b7e04ec39a819f06464b1e40b87d6a58b169c95e52c383b20c1a960c4fb0a894afe23a84c4a57b1a4c42d52bba296131295cc63308794ade08681829133226417652b58722098a959c569091d2ab633a8aaca5630f7c14852afa556122a956c3af0b2e028c0c3c113030d1f0e3e1816aa557214c3e652a98c66493a953c47d0b191f0e3de87c2a547458c9518264a54b08bc34f52a3808a43ba950c1f70515462e05080c1053606748c5929f8f761f6294ec46924994a6e01e812902ea06442c6529780ce4a5a8fdc62303e11c963958725059647ea94cc0fd05ad4a5e14480d28f670a0440187b2a3e7135426d91f2a52b01a4924522f8a5a0c44917529390160bb2948c5ef0e55434e40e87f50495129e02084a7084d0096012845921a547ce20891aba3e646aa7dcc6191f712cfe36b8b3ea51f0e8c857c6ef05ad424e30c80470855412e045917ca04b08d41d1450781fe141a7f7c5ef0bbe1caa7dcc04708513d6601e818923ea1cbc28482d92096104a77bcfef1dee42bc8498fb901ce3d64043815f204a48d60329234a51b1814208919508fe08dc3a8528b8c1611ac4355259808a4962435c04110d54a0e2478853104549c63059270a3af18748eb4fb9a5063ee2944c03d01654a0e7f78ef7215e0384849516780de459a358c2e325051abe35785d90d614a1e036915aa50b181420852738c5249ca941c60303a94a0623b8664a4ff0b2c19f50af9fde3bdc10f90aea4fb068403291b0951b09b4546527388ca0c3a857c169215d49c62308426a42b17240de5177a2ee01fa018c03105c20752868c2cb07c60cfa862c5730a8d41ae019860521a60b84825c83f0f5607527f7c221212649f4868821b209641ac010803b006e00d48628fef1eb2112c286823d24e941ae939805f240649cc93e90d10436412c02f906b0c0a49fa835d04b20d64a0490a90c501f600cc7f790d3107e1eac0ea82e124e141ae82582d920d5484e02d862323ad434e2868412a0d7017c110909300fe084c238846f20d6434c862805b0c46436c0198fb903aa484c3ef521580be4a0c3f68843042641ac02d8623240e485421a528380be20e4941927fa4fe4312941c0330826142428681271fdd4a0602f927f88de01fa909c841242614b421a527da4e6017c110909324fa008401d8039006e00d4862904b1fde3d64286823d22b6111c93a527da4e611a48c9527b831206da93cc3c904c549de298844f086949d630291952252104a939d02502c249c611190aea48b0e44133522380c6491225bc46700fd12c62588577096d484e35e9223240e0054909526f8c46016c13a84bb1519488e311805b0d7a488c0f8526d8ea649ae28286f1020d147602c851ca4b71c242fc40558426015212ac2551fe3197c7f8511987ba0fe286ac2cb060940f611985f88e6f14cc39b451f8a3e10aa815c5e70d3d3fc604482349f8718b486a4f7f8e3a14827bdc5c50ba53dde2d285d283eb04cc0fa4f678b9206da7aec5a70f013c9602f91c699fb0bf4290434390421f1a02ac055088e01ec32a84690442194c111834319fa1d8c8154cfd99fa1d8c7bd4cfd888233f486d8763207933f63b19030868711041a191191eed0d0e2208fc31ef63dfc92d834302c2) (ReplayFast.packedGroup 6 0x160c2bd85d30b9a28520aac1c51c12016c311817902ee1af4420851d086a37b429681550622481a0ebc17902f648ca01cc9171c2e00840128607073a0e2c0eb86d30cb620246b38039006e09846fc8dd90d461814286847f082a20fc3d582230062384a404cd97101205944568dd8901324646cb41d79b2e075c6b38809123303a470d480983ae359c6cb8809115b05e42c1858902ee036c6de816902be49cc7098ded23f244fc1998542901320240ebc9171c2e365c1ce838b0af6162401c803704c23764291850d042638841ce817507263824146891b1b7a09f4595809d14a10096456802503ae385c48bc03b1ace011424241d7804a365c70e88ad03ae090c6fc8039008620266b3848582ca37620ebc57b0b16102c25a80251b2e387424388ad07160e7413381d70072010c6b38dd9090a14460b18e12890b12146ec82fb10122ce2242cdd9081615ec2c48e230a5214420ebc57b0b16102c25a80251b2e387424385fd115a00841c5839d04ce075c6b38df9090e17f40e987e7107a1044223844d22b638620ebcdf902ea290c01080371bb204340ba81d70fce20f449b8414804b00946d480dd0909242e520809f16b112168918dca890305946f24025915a0e2c1ce82670b1615ec2c4802511be1204242803b006e12d42918917123211c448549198482121c5b2894701ba448c6d749178b1215ec01d80370a46162c25a8481048224642438b65128e245c9248de0928f05d449bc10f1485246601d890b11631b5c276448587160e7413388ad004a237c24082411162121248bc58b0af6102c22584b516b11216120838b073a099c2c585830af612cc6bb84850ba617345b4490b81d638e2240c58b0af6354c01d8039006e12d4708890b090236246d1857b0b12148c2868b64921736246d1857b0b1211c436b915d1b4a148c367844b0a1a32fa46fc0e7224603846c348b18dae1b3c5c8487987d62d4a404c175021a290a288c51116c903660bd817705120362012c39d072600948918290804b0094404817b02ee037443c80cf1aa921e6073802590120e2c1ce8267115a009443c8e11004236446a985ff232a1f7c35e88b11b2a22fe02791d691630844434c1691b3d20261c5839d04ce22b401288791c2221a46c885ff0d8e00840ba8177232a1f8c404891b1b0e09dc90c82aa90d315ec2c588ad007612d41c5839d04ce009443c8e1102f605dc45881d30fc621dc43480dd019e3712458c03b02f605dc6ff8487165209dc0678db690f3384470285ff1b5a074c3f3883d10f200ec0228d7d02ca379a43ccdad0042162c0ba857b096a38fc2438a43082a039c6be8037021e379a012c8ad007200946d680e71af900962bd858b02f605e48b584b5115a0e2c1ce8267008600e40bd817922d600840ef802510f2039c6b74879848205d424385fd10d22ca45218b3910f209d441e84150226082c6eb4025808600e40bd817922d6368c6a98d890bfa009499a8d94804b09d430e804f03e21fb441c8024915b0e2c1ce82670b1605e41c9857b02f6246448581c3039645ac45f801f096a101445688b104824ce46d68da31b4a365414686c704ea250c10d86531aa6113449a48b18af6162c25a839d02ea0e4c6d48e4704160a347078275126e028c45848ad87160e74133890b02f605e40e1801f0af6162c8b584b502ea4d144568dcf07160e74133857b0b1605ec0bc890b22d612d40e1801f117e072c48c839326720a3446f490b92320e2c1ce826702f20e4c0bd8917128e3844485828d038a24c400f4dcf813e36a2485ce1102f605dc48588df1c8e09dc0678dca91bf242c0bd817701b205e40bd8dcf038a007c20188de9c23384499b8da8928f245c48c838b073a099c2c58179072615ec0bd84b50806007c0e2828d1236373c4858e11128e36a2708c23d048238026e7cdcf04ee09cc7084dcf8b16160c2bd85891b7209d46e7491b82f605dc06c491792320e2c1ce82670b1605e41c9857b02f605dc70e8d971c4237e448b8243096a100c00f81c5051a3824485827d01b236f248cc38b073a099c2c581790af605ec0bb891b1c3a365c45f8df90486245c25a8403003e07142f688dd1c124d040e98e190fbe188c02d86bd03e209b406c8919018e36f248bcdf9048605e40bd9345090a121c70d8e170806007c2f2846b084d22fe6cb8e1d07160e74133858b02f205d42bd817b038645ac00f84b51c2e121c48b809d117d251e6ca8d871b2209cc11f890a923747f41c5839d04ce4cec0bc817b123608fc1208d910386007c120817b02f208fc6c8916b0af6162c25a8d95073a0e4c891828b1b0e251c1398675126d251e6ca839d07160e4c2bd828b1b0e09cc42d894692370e2c1ce8267267647f49a1857b0b1612d4891891aa68b05e40bd8915122e007a240d345090a12046d153459b4e121c71c491b873a05e41c9817b02ee0a2c48588df003e246446e93451229237e0bb891b122e237c9a2c0c71b8a121c6c3534387160e74133858b02f205d42bd817b0806007c48c88ab268611ac2598915099e027c6d3534387160e74133817b02f2100c00f85e52676162c2bd8427096605ec0bc8403003e17cc2f6839d07261b5c99fc6bb22460a2a8fec58b02f215ec0bd8da923fa007c0e185e50bda17cc700823d267e38ec9a1842709661b5c35b53439b52))) (q (q (ReplayFast.packedGroup 6 0x35e40978e3b04ae391425080db1b5107d60bb80310096160c2c481f4825f00c409780611af2147470e80671b1d04be28e8031025e38746bc815f1bea01946c7412f9c1e147470e812f00620e742c183930b120174031805f1b960a2c7218df50a8a09cc2988bba8a3b05dc09780310096160c2c48b5b1af207d602e806100c6017c6e58e0f1c8637d42a286230a621474576884901821fcc0fa4b5b96b636b60b48e2c96b705dc0ba91e0825f00c45ad8d79089a390c0368df51b5a087c0974dad806201a46d68dca96b700c4031844b1c8529f635f9194907f00cc3d5d285107e1eac8ca44a1808212848da4283873a0e2c0ba817b016a02e401f82628063095c7228a7d22ba0a0c7218d7916b64a2c71d844d0052448c6e584c11c8e1b5c276847f006236b60708e1c8063095c722928b1c76085c10f8e011c5a4a14894803096b70a0c6bc8da92246036c6e540318c0a05d40bd9195006208dc9448de494fb095c722839d071605d48ae8e43050635e46d6820f042e383c7008db31b5209a42298a7d013a2d6a6d9c02704ae3914370928b09da38ec23f844d23564a126d6c2831af238748918d8f81c2372a141c39d071605d40bd821b0442009413180350165095e14182210992363c6d48257073a0e2c6d9428385063712546c17902f60714037801e897700d405a42839b5a448c0338e0f1b9e38740bb84bb0506035225dce430c46016c891805d1af211440bb8e4709762a3406a4dad9b1e36a42648dcf1c3a36b40bd817700d20ab40674dcf84ae363c6d484c9073a0e2c14b8db384c636b62c581750af605ec05c80b3008212b212bcd8f1b5213242c581790af605ec01f8db31b1e36a401f817502f6095c6fa8dad1bc1095e6c78da91b9e372c12b80e51c39095e01f817502f6095a6f0ce1d04af095c0594dcf80ba36de0af8d789b5b373c7218dad1b6e383c03290db1b95373e03180691b8b35e40718dca9b5b086c6d64db79b6e01840358d791bea081c0974db79b1e36a40bd803f099215ec2c581791b6745ac25691b49b5b116c6bc4d8f9b1e03a46bc4d8f81be363c6e54da782be37d26d2ce11048637e26c7c05d2245361e70d84bb1c31354e41583ec97430fb4563c7f9105d294e5298ac701b6037c6bb4ac79aa6038c6d34a539aaa361c0748dc88f4b05d40bb81b4838305d40bb81b6825f05747164081842235aa01cc039010204bc06e80e11aa504be0408025025e354c6c3806502be363a097c08100720094025838b02ea0e4c0bb80eb01ce35dc6aa806900ce01946b98d631aba188c0da83f90a62070442487f3025d07066b18623073a0e4c0bb8435088e112c06a8d6f051a182c36b862506e2195a097c17703e209b406a40818072009402f806300ba04bc0408da501ba371a097cd8f01ba36ca040c17502ee06d41c9838b0a620fe4012817502ee06d40308003025e02040ad8dd681030094001817502ee06d42c1812f0072017402f858900c615141c9839d00c20a2c040815b1b5d04be0bc817506d60482040c17902ea05dc06e8273158e056c0998d8917420d7c0904039804a012c1ce81750b060e4c2c481771b2e00e46de80db1ace017c03080631bda38241458e190a8a070431185310102026656380c515fd02061fe80810186030421b8a53108604bc04c87a48073017403280389b47057c6f64d9584260a2a012c38b004a05d41c98177036a088c1fc498b87d6262a016c611007611b40164cfd813e030c6c349478cb6485a48dc39d0726246a46fc38b0af6195c4a382249173116422d8e3883730e2c1c983f90af6160c2e9802b82ea05dc0dc40259172354c015802501d635da45cc02b004a22e243cc7090f0903660b28dd6804b03640158025073a0e2c1c986db10f2098446f8d7d0416358c14682750432294248dc28d123532fe1c5839307f1225e1b5812490f305ec0bb80d10056225c01580d9004a354c6be839d072621e4105828d04321b6c1058d6304ea29466b5838b07260fe436583eb175d29061b1830890f335f436d8a410db6358411e82111ad60e2c1c983f90d9621e2520cd61047a35f41ce83931ac60a3413a86cb1661251e3b5878481b300ac012865b0daa251c46f8d5301ba03646aa49c7804e008c6c848df91be00aa149c0430525267631686b6928f18941ce8393267d24de3b183eb1339246622c84531c69245e31786b6917303b40738da6912f03840738d869013011439744838cb64682208c17902ea15ec2c4812319fa04820ebce171c360556308802c807337b40af8d66805b127c213402b9b2e162c0bc857b02f600e4015801f0806385c0168e1b095e120c70d85830af6174c2e689c6805b365c0bd8179007200ac00f84031c2e00b42028e190be217d40eb80250c0e0e741c586db089605541308df90d46181423f8411106e1af442088091ace187c0b48e251c261da410888971c1120260ba84711172027448941558432086c70981691acd00ae6cb81c31bf200ac1c5839d04c217cc01c81d7004a181c40486530d4611fc0aa8e1b232e11bc0748d6682ab111c0e18df908d6119470b8e190c0a055441b84109013071470481c31bf20e2c1ce82610be6181c0bc8175072615ec1cc88090db61a8432b87850ed61d9438a87171c260cf47128129062e3764170894e915b1c543c248099c36) (ReplayFast.packedGroup 6 0x66a448c2a7111d222688183f890d30f8c950483f88ea165c2b847e18e2e1e0a3d5c5a10309162e26480f28a6f136c079451f8b3e027c28ec0f30f6e1ee43e9884f25660672288c69d0f0d12fe2e481ba8903027c0c24313862609fa208c5c1229a066207ec0fd215d0e86022851e873300cc302841283fb157c2ae8553198d06e60bc817b1b9504be32d89168103183c8f4404b8006455a011c031073a0e4c01181b90072359c0258d55025e35dc0fe8d730c5248ac6b784550102358c145827307420e645dc43a1897e22446be4399804606e46b3804b1aaa02046b1827307260e7414581fd1ae610140188179073205ec0bb85110742070c10c801f00da10ec6ae833b09010e8601181b903fa35cc01c803124560e4c025839d01020a2c6b38d551ac609cc28883a1082208921d0cd6f0af616241d045119ace35546b1827307260e741458039245635bc2bd8589007a0e866ac85230a1a2f22040c023037204bc6bb8039006207f46b9922b1ade11542028a8d041600f46b08d5920d602020fec1b9004604bc6bb804b1aaa359c01c803102f2160c2c4817b02ee10b425e844f21b6358c0e2820b1ac20e846b78403008243b400f806b1aba15142988aff0ca607f40fc8511173d0e866bb844f085a160c2c4840b0c0a00cc23982111ad641ac6ac8f591aba151465a412f8062012c1ce8393025e0a4436a865b264e0a2c28e8023037200e42528d670742162c0bc838b0b0616240bd860704164a2c8ae902f0d3e35846b78d73046e00cc22592750a12142c2868d811ab2084401e929b1ad60fe400f8717126d04be0258023037200c409786db0c5622441088d551ace35f413b8a50825f008c0dc80310a3a012c6aa8d6300a604bc6b980390db64a2c6b7844b111235f431291ce825f00e42528465080a05e40bd86070c521b6c6e7812f003e1a7c0e188de8a3b00e401880030a391446136827704e635f45628d62809700e40188db30006147401181b91b6601a46b980651aba14c40338d630c46160c2c485450096359c2bd8d77089e49bc93b85371afa21246c187f30c5a481c40c83111ad647642e98d810b9a1d7466386551a6906e60dc8038890b181441f41b98062121428e82230371121600180350049075e10d826081b300cc302919480531a5405a40238072008c223803121da22e401880d90a39008e06c80231b6e00e2011c02303ae00a40768e40805300e40148da70fc2075a014c1d700d21f82011c485004600a44e3821910d100a601880d9090a009c01485111b8a37fa288c03101b205d40bd8d8e890b036401880390a3a121401c81d70a221f840bb86bb80ce46c2288c39d072605dc14680d50fc1121601c81d70062181c32d86d3090a1a7c35084a504be144401884a50c4a1b4c32d86bb04da1eac14487e181da36b23d5c031094a11fc02880ed1c1a35e48fd9107250914460768440890b00c401c80d902ea05ec05a869d016510ce00991ac83af036401884851c32075c2888e1b123610cc71087ab004a36a46d147ab8062246c5dd80d9090a38640eb90ed1c2e00c40ba817b016a02cc23f823704be37e430287aa886700c45dd891b0a22386c06c84851c32075c028817502f6186c6c380e90866365c071884321da02cc6de88390fc2385c12f928d1bf136a631380110026386c303838b0b060e4c2bd865b0da6195c09585d30ed217341fc917e9777008c5dd8d969b4738940718dbd00ce019470485371bd9246e2888e1b090a01cc239891b01d2365a48dc03101b23712288c03101b2147401c415588d605520ebc447089a11440eb4485890a01b46d14485880a0364018817902f6009400f8bbb2456385c22c8da31c2e070c6fc8605004a1214709906b1eb23762242c4110909036600180250082036470b84590006009401e80d91bb2246c10885109237036448d8e190006009403980311b9e386c0718da71b79246e0018025007a03646ec803100a2058c70982111b923824710891b111236f206cc0d91b7208446e381630006009401e8da89b8f03846e04db9800636ce6d3802481b303640188dc90006246c0708db881b3000c01881eb01b2371c48d8003004a00f46d94dc78db63f1a06cc003004a010406c891903d600fc018860700e6371c239865b0da6189446f8de09b931b4c7e34dc783d6000c48d80e11b8e37249378dcc81b3000c0128073006203640f58dcf007a05940768de29bc31a7c05786a081b30594001802501b200f40b482111bb503660018025007a03626e7c6290006009401f860702f2160c2c481770db611948b68657044a1da41b4814b0a8d372e0e1803f003d371625491b49b6f14740184db382ca36a26d6c0e11b9136a66ec80e11b5d369e0bb91b09b1f097c0594bbb82ea05ec5dd4d79894a12a471c4bbb804200a40138e171bf212a412f80ba96b7000c8914aed88be0552562c631239d147625291b489032e7c56242578dba181c351412f82f205ec2f885f3003d00c601882571c8a04bc2388d7883eb00dc091412f9b4e04bc6e58065224504be06d8da9025e38ec0fa8e010c0a00cc01884471eb212020fac03104ae39142388d79043236b2097c2571c8a11ac018c12f006214746fa805f00da07d228ecdb702c2088c71641f59c86114c6bc412f83ea35e4018812f1b9601946d3412f83ea)) (q (ReplayFast.packedGroup 6 0x274114933b170a373c3e687f923ab21b46a142f7876e0bdc8ea8e00a2870afc8a153958b8e051c0d55143836e0f848a153938c661d2a52ac1b707c20eec37b933b271a29529c8c3d718d138fe3558e3ea71f133c447538d857e0fe271dce3b18d12a5e1da89c7152d4e2e99d8b8a8c6b18d43a54b8585420a6c5c24c9ba3760912189c7d50fb21e84401831294ab2fb452a8b2f17d2326c2d083b90cde4d8e3e89362a70f0f6c58c4aa797120274553533ba6764e1c663933b271a1c5c9c59233a466351a9c6d27b19414e2e99d9289270d4e2626780c501e54e1e93d81bca70b08ac1568262a707435c07b53798b364de29c0d2db03794dfe66381bca6fb0f6446f537b8b360eac9bcc10f03054dde06d8eb8a4f70f0c15c836b07f207641b582b907860e3c1c883e124f54dd6349903fa56a0fe2179c775078616d466392db05fa0bcc81f8192a6e70bf40c9537187be0abc1fc536f8bd617c435b451f89b6147a9b6c09f03014dae1dc8480a6970ee4874533ba67632849a583ef26964dac1f08391071e0f0c9b64e438a021cec3868e42a6db076493d536b87e24d2a723c0c31c8d4da61b583f8a6cf0b2c19d534ba67632841b5934aa6cb136c2475009a0121df48025363913e1dfa9b0cec50efa3b02014c02904c14d2e99d8ca126960f0c1fc535f9cca3bfc0748f8ea6bb399472880df1d7d4cce999935b80be052a9accf8910fa3ff29abcf8902c23daa9aac39704c14d4e00280cea6a31eac86b80ee8f870ee43e190e885eb0bd41d1534f90261f1a9a6ce730efa39ba9a5c2b9057645fa9a4c05f02a14d1e3558436a4f70c1493d90f8a68b00dc185533b87d24cea6d1c6050066368a99dd33b22fd36ce3478db2a68702ac13053418e86051c19f533ba676352299fc1330645333e03c8653199d4cee3288de09a4b157c2ab8d249c1f16bc70753399a224c1606284d101e9079616581e5104e1ddc982533787c608ac1e181d903ee098c369911c8cfb042433e52178186170446f4e119c22485a99ad1a70e094cce16680fb06094cc61668306a63b371c989c07919a14c1e1e391fc8cfb02540bf467b8f9205fa2eac67d0baa19ea982c2cb104e0f8c3bc8dcaa5f3076415d8264a5cf382468852dd8e2e331a96cc69504c94b0e26a92b69a1b133c68652b79c264a860618e448a3b136c2cb851ca5372944946cac726054a2634992da9c771f4c0608e3b0ad60672942c24b0cce19c43c38cfaa4ef48342405275a1ea04aa937c1df060948fe0e58306a4671e646a1522b813e436290bcd450f323502900c4d501e547f63488786a3f71a5413151f9875612022c5c0bf0b1547de0fb833ca3e70f5470951e98aea161425a51d98ae64b328e8c38f060946b63bc822f074507961e181e50e360c1a71dc16f0fa61ffc71d881ca1fb19bc11482469c6b02c471a4e45a1fa1f623fdc0f30f5f1ebc3fd4c9b965e373c52a46ada35a2d12339c2c3103912e61ed819c8593033472242c799361e2c64e4085818a0f5c114829b076e1dbc0b685a1013a223c6e787c70f9a1ffc40e87bb0ff209fc14082c7059203bc12582450c3a07b435684b90ce6009c04285da9beb03041ed8df480cf019c06951bda60646ee3fc87cca35b373c53651ab94aa12045e141e383c646da8cbd1bb00061d428c5c18f01624c128b6c54d1a4945ae2e091868d7f16ac35f5107878a46f2881c59d0cea3832875c65b04c5438e01e91f6a1b702543d5503d83b20c2a7acc39707120e747124e4789aa03d2722c0cb003d317e62f813515b9390e16786f49417282450585f89c830b3400f4e3fa30a0f6c9734e3b84fe0c6c0cb4e39909e1ee271ac5b3032538b60fc80cd051d20c63d788309c4b442c81e83a29c470f5406188de9c430a7c1518b2e952f2a5c2408ce49c3b21dc3f14b018746442c11785f895932c045e680c315912c0606080c51601386e87183ec9c3301042154e17802a054235fc4170959074635f81d09c27030c2e0819c9c231e3c3c98d3e9c1f04740c94e0d8142382626792d49c0b13f42904e018cea36f26ffc0a101e537d62df819c9bdb0f2405882669bcf03046f2c133032d378e41483ec907f1f7441f4dc79a9232846e38de18f1e351a6ecc13b0b7e066a6e7c5a12621372e2fc874104020cf20f0c1e10bf1371e327917e9b8b1de432f83a28e831cf43a085f89b7b0284125485590aa1fea6dcc1cb05860c1a6dbc6f70e3a1dfc2cc8d269b670f0c15881e50456098a6d6c6b30d6a17e26d4c5b32625369e1ed918a9b47137c8f948878b62221a6c7c3b52661361e1d792d894831c7452049178562245a265c4cb263936062df93329afb0ec495b4d7987864b0a02cc05924ed35de03291f889f300cc93a417180a6480207cc17101f105ce20084f8810b05cc0424d63876a1a323f0c3c70fc11eae1dc87aa9ac3016c8fd454b88b2152a17bc3b725b903f617b80fc874318541d04d5d87824be2663c5b5260d32d6237923e808f011c8e848878eea127c24a888710b51a362cf868c9793167c3e4868c9777458c87682609773046c0c94a41859604745204b9f8b32043c1dc8182958b07dc8e44a8d8b4a139c2e94a5187520a8c1f649c78b364c42240c59f090124de0af90029237245c2fc8777059e43aa48bc1fb0d6a447246fc19d253e03d245cc5bf026a) (q (ReplayFast.packedGroup 6 0x5c00480b48e0f31a46a387351a6d1c0e0fd82948baf1c1c2eb870283cf3cd49bb8f88800300040f38d0d1c2206ec3888cc70e2e4e7a388ccc70e224b6c50c8175078e1dd41f3910b0c7a4c6a710c3a9049538460de8d0d86d634326ffc0030245343600083df03ce0f1c8954cdf89de3cec66f8d0d19e937860068003016d371e1ef912a9a4b0f1c39085ad0f11047e210811f226932f66928cbd0ab233326e2d1dd00fd36e68ee91929a3b1f4c096819883cf079c68e8001056a45fa6dbc3d107d936a605b81929a3b079c159800099f346046a441e799f20bdc1b781e699f30dac0f34c5f8b82030c26a937c961f317c09b8133161d333e27d8ac9882e44d20f3cccf159245fa08cc11903ce0c2a672c06b051d333e564865105ed327e839903104863cd235dc2910d760a325e6c0d1264d2f0e02e91b08e3707ec147470d85961c6c3868dca975b1de49054285850a47225a8c4fb0b56105c290414381861354722916a827b050c09e801e95930004563c3bb229d2a5e01e803f061524ee1e387a8858f38441638c9e913716ac8b442f785ee3522000ca97037624ec44d817526760f1c3ba8001158e0b2c1f28ac907452cbe9ae935f01b6038c79d4af78ab23472564c5b5078e4b6c6638ff126e52b1e5f7938b27222a5c49d889b0b6a0f1c000834725b6331c33382fd0326025494d8ca0952f0dac0004a55821e3c4249fc09d238124ee6a4889b127606b417b836f000124ee000836b0375226e75180009127140c2c647ff878a046493747b59c7e344230bc7d30ffe065c13f812d03d60cea28ec6710a3915b632a807e8a3b028428e448d87ca4d02189c71d0b5e0c4a207c6f7247d0c7697d8e0881f30c1430b830880034cec07c8001078a0c7496d8cc70cce1c5c6508bef1716351c1e9835b14a220ac3fb9303014233ec8fe923287072b1c125431da67603e40418bef1a9232846e3931d22fe33441e983ad063a0fb441787bb26710c761ad86511a8d0bde6f08ca0810738840418bac859f08a471f4293899e37fa07cc0f900024e7466341e1823a441c18582cf03c103e66a48001035a2c6400083c5035a03e417b8bef270e4cec5c5822905360edc3b7816f05260fe46a1831d0faa1fdc3d08db921f90c760608249032e0b2c0968307040a4d9a189c11d21c90bde00081ad16324cec00081ad01f22e2c5f782f71a924e1c99d8b8b0dee00041e2817506260c743ea88951a860edc3378db723010c761db80c104520a6c0ce81971a86158c096866f26ce1dfc0f592f711250c4e5c583b70ede03049c38229053605bc1248c690faa1f6409983130f42200c161827f063a0e0c3078dc50d410e0e1c1887d1f3a19bc6a14383a02a1d948c042f79a920a4e0d6938707ba09240608229053605bc3b783b718d204cc18983f126b104e63ed838281f300040d68b190526199c9c5800102720f1407c82bf07f20e3c1e783dd060e072c5f7822904921f543fb8247076e3522149c001035a2c6400083c5035a4e2c1498bef04524e1c06082bf07f20f7412487d90f76200c14086a90dc6194c264931301e90a4e14d8bee827300040d68b1900020f140d68bef267604e4333938b04520a6c9c386f701820bdc04a80a11c1e0afc1fc83dd04921f543ec8895100609fc0f5840f0b66064c1498119044a194c999807f00ba4d5a207cce519f216641db877e85ef0304114829b270e35241db824b0fea1fe43e9889b033a07be2b1877e827300041e281ef012a06b499d80f92716028409c8af70b66064c14980d515920afc7c882431ef104e615f8bef018207bc9c5822901f200041e281ad270e025499d83f907ba09243ec880305021aa437184c902721eec66780f4827303049c3822904921f64401827f03d61bdc1db81391c7616cc3db81930526089403980f48493379c63440f981f22fba0f7c2bf00022fbc1e281ad07f20e3c1ee86511a924cec5c583b716324cec37b81ef270e2e2c114829b00020f140608e3b0f6e1fd407982450992072c1828653031236a20f7cb8b04520a6c09c8b1718ce351406083531e6a465c7c4413985ee33ea07cd33b05362e2a000c001155103261fc83e1036d020e14f829b16a1000699d800103de0f1c52a88650f061e1433385b1152e2e2a026c0c10a39000699d8b2f179a2fa4153809d076a24fc49d81ef078e295416c88650f061e145ec86670b1e16c44e38bc30f8e1f3426d87bb0ff2214c448848f01ee123412582491c1215b4041804d004e103c1bf81cb06160c1c08482cb174607543ef87b50002032409c80f8979b07bc1e38a5510ca1e0c8fe8667179a4e2c54bc3b5013a0a6c1148a97193746ec1254bcd94aa07bc1e387850b1e1e0c33391fd10ca4cec5978bc3013a2a5c3e688531c122f32339c1eb067907be0f78aa88bb70d3c1f641ef8ce606f20f6c1ef03da176a553c065029519ce5f783bb14aa4cec8a18b850ce60b2c1838309039604249d18b89154e0ed464d53a3970a0ee487487cd0ff22e2c04e8229048919ce5f79143077629549c58d49045202741da933b170a05b43b78dcf0f8e1f343fc824510da072c631830707ae19ca64dc229193605fa9d0c5c703554e361f0938ca73f48cc6504a55837a29549cec7210e2e351c9cdc5591a4d4e662d584aca72f137c07b4a559552352452a91432716) (ReplayFast.packedGroup 6 0x43f40ce82df03dd19ce06086c90ce61bdc43a87430ed921d669b85bf11be01e432a8cd08ce719cc3a1887524c23e82339c76f02de19cc0cb819d025a158c19f877f05864672339c7d50fb21e8440182c30ce609fa43acd3710ea04d48099261041e0d029abc1ad22fd491e8899246a683463c3965285840e0982874c1db21d149de93b8e1290f30f2c43c4bcd802e00445e64a1194224a1499dc3cb07454ce6081858ca5cf16ac25a92e709654cce130865b0c261a7a69fc3b11a7e4372993c0170022033a986c08f08f9034e00a800f01a54b9e20b84f0a2870d2c1915125a24a35f2532c3b1021a29946be5101807a0482874c0af04c1021604281bc982f0ec486e91252285021604281b6914b1bcc28182d6810b305c04282ad077a0f7c45292fb0eea000461c8aa9076208ac0bb90e907464b1c161810d220233ec2cf809f09021f343e58853101e0ba40e593850cce4b9a880c3b10d3a440413386f7012a4c32452c00118720ef455490e918d20d2c98188a4a63b0b4c19e42eb858a0baa989c2ad03ee4bde1f1911c8adb15b4112529b8eee0b541d152858bea007416b526f802a001c05a523f802a02d2874c3bd055a492a751c3bd260514de1508536894312842914c17982e06da288c3cb0a21305e60b81bc9b330d9c1fc48ad8b5a22b260bd2f7182e2aa267ac475099e131260bc085077a0ae467a83e1182e4bec9638237076236645f78c691a8e344467d82c5021a0314240859f013e11d426787cd0f961eec429880f01e2122c17682e900f21bf427c4d99810a0ef42884d3f82263a8a691c1db015e099260bc001182e30e267ac08518c70ae4619c3bd2495305e554808505720ef492583e107f20dc41a388a5821a0ec46a4923f224a43a2042c08517151a361e0924a8adf0f44634448f8fa6305a16ec017001202ca11cc5b1253507361aa8ca0810b06f4554808505ba00043468c3318720f044ac8347013a0ed48cb87cb101e4c0c0e68d47021a0de41da82ed0dee1bf43c285ad1a4d07361da809d078247f48cb87cb101e1f344298959068e1b0c1f4877b260608e42b783810ace33ec6a3879f021a229463182ed05d220e4248848f0c061bf40e684d7082508e615b83c124960ed404e91fd232e1f2c40787cd10a61f1c4ac8347021a02741da816d18c633d4162823899eb31346288cdf8b3e3822631c667047e1e0c37b82ee986702141e0868d23fa02e416e800118720f0415b809d076a00048cb8c3306f64a12619c3c112b20d1c15b809d076a00043e5880f18660dfc08682ed1e221bdc09285ad0f0930ce3e687f90f8e36641da816d24de091440e468d876a0b741ef8085078200049898cdf052e0a9c92583f9186633d46319303068e1a341628d3f0f96043440782ed0dee1bf43c285ad1a45337e04282dd262602e404e82b319bd4c4e1ef83c1013a0ed400085b10f0a1bdc61c82b324960fe46348347058a0434986cea302fd4c161e0930387be0acc97dc37107f14bd61e08784a5371a5c3898780a4b716c43c387850d0a1a5c92d42dd85ba06da925c3dd17d30d941fc4b85854e2e145f451d58c5217e28d5c7150f01460600180d285bb0b740de4c2987ca4e5260ec3d319412f66062938e97334b7c8dd868c85bb2e2c16e8aa8927f1bac98c874a85bb02141e082dd23fa02e400083b523020d1c8ea893f173246ac1b883650f9604345f58ba3101e0b1417686f70dfa1e142d68bd8927f0ed449f83c100020a6c114926f25363074087868d1852492c3e6529b80020f0449f829b04524a16086926f876a05fc78887cd024a492e3fc85ad2602092a8eac3f7230302141e0938d05bb0b7455447c1901e1f0216ec08517de0274000829b18720f0411482dc98434e445f742dd876a350c086817f0f9a1fe4942424585ba091260bc82914a1291e1ec88130fa60c840cb81eb017e0a2a436c0c31b01021604281b68f9f00f49254085810a06f2356c3d114a102160428d4884730ba411c881c810b02143e78aa91716373c3e5880f013a291c00086ad23020afc4368beb17321bec1ac810d25ea45a2436cdcf0f9a1eec000829b0ca621b460b8079260a3082436c29b013a0004086916906b2351a3e7c085148e1ab43e78aa88d5b0f8435647cf8ca22e2c6e787cd0ff202745f7829b04524752356c2b307f20e1c1c48ac5034221a2042cb8b25360004042926f25361f3c5d18a6d0d5a0a6c114809d0f9a1fe4436865118c549be3e78c6514da0d6493747cf858a4a6c5f7939104522aa41db876f02da1f3c6e7529b97164a6c97bc00118714a6e554929b069631a294dd29b148e0acc328809d000204348b482a71a854bd61db930d1c214a6e0008c3925364b1e1a5835918c9291e1a3837106ca4a6c0008a47168a2cf45c383b1220e043416286fb1d454a6e0008c39155249be1db8dcf0f96203c91fcc691a8e0b1437d810d05d9482e19a828a8f8704343e151c18c1a09928cbc10d02fd185e1ed8616a2d33cd44468fcca287044c97a512b8c121cb2883c5a11af943761d8859b0226060a7f8c037024137661ec8dd89f3b17743934a658f96203c174495d827616fc19192c70335256615b914e810b30dc4ac895d14ca30045cc8b3d010a3082751d12505d9227644e90dd1af91c6638c85f89c2316841dc93630f55343623385448e23))))) (q (q (q (ReplayFast.packedGroup 6 0x199c1c58266a78f009c22052e98b4e4ba25e4c3b51791228603688a0a53705e494d53c58e86150a9e1c30724b20c129e0c3b503094efe1e783a2a77b02241d153bba0f63afc2269082a7730f5445c51c780d6471a25cc0c109714ede5cb936b14994ed659780e101ba039472c53b381da03ac72453b180da110a9d7c00d000602ca9d6c55b16c14eae02084269c3312a470c53a985362d5a9d3c29f05462cd29d2c38f070a0c1a9d1c015000e02da9cec0ff02454e560e1939483c70f0c13181e304cd4e6e2da87889c1f0f1470748a789fe229a447c595111d387670e8676a72b071c13153918cce008a9c7c29f16514e3611f823d1ea54e2e31e8202a70f182c214537794f2027c64453738aaa2a7a9b1c55519294d7e7298eb901d63b32256c5b309594d660e19358946b027c51a490985460a7c48448a7859a229a9aec0050006033a580c3c316014d660e28224a6af18442114e198c22386251cc0a1013a28e2660c55d0aaa156c660535385362eaa720d10b1c820e8a9a1c54f1a3f15742aa8d1e926f24dc75f533f9d7205947e64e17801a385a919c3db02de48ca38cc70b0e314b7e2fa85e30e5546ae2d691aa9733028c3388b98a30305dc8c081aaa58f16b48c18784a5271bf469f52338fa6204c40e819704f20c82192c3a3064a0a2a5f4c3bf17d119ce1ec86729f431d8c3ae8fa0a3db0d941b582d688674c9c21985f8a33b01749a9807ea30304041d14d439a862a9a8a0c34b1ed943f618a8f70a027076c9a14e3b8b5e148a19bc33306e5040619b81009c6b39640b28f169c1b00d48db4dbd800a46026ccc005000603426a1c015001e033a28fc3db0182147a219c4330032033a6a0c6990e261e0a080c10119f31bc416b495d858a0f644ae4c678b5a216a0c3c3b10b36061a61bc65b1a4530861e48e34948f04cc5234bb98b5e0f240558bb8983b027c9c18480942301ac8a048998182237a43ac7b701e91dc62e391e686471d0c0a642df87820a061ee8d9883df0b1469f4097878222b2042c0852466025a0e6c3a705d9021619183e9000230e40e683231a86285450c808503de331c96d87130e120b7c44c8bef10ea0f344568d2725b6331c37b82a9000230e41d38a1514321dc438487130eea0a045084899a5b6331c38487131a860aa40008c39074e285450c83e9183a0fb441587f7113221d6343887491334b6c33383cd142a28645c592df01420a0467d47718ade1dc463442df8002350c1548899055a2e2c96d866718720e9c50a8a19186e0dec61082df10ae33ec3fe8dbc986f00046a182a9113230e41d383ed1056213c610c2ad17160f344568d2725b6199c50a8a191a220b7c67d85971c19226666386f725b60f342da8c39074e0fa45f782c1183a09641f681931056042440682ed058a22646344bed808609825c2c3a707522cf2509c2d1013528461f181f70c823d64817828c8ee30b141f687711055226666387090e260f3445692db0b6a1dd40ba82c104a2096434381bb03260f9488583a305a2049c00588758c8217e2191c323012d201690786eb1f391ed644c81ce8ee71cec28085428ee3203408882ec84df09bc19046ef89ae03da339c7d7102e07b22b5c2db0fa914761ec8c68864719446a386530abe334216dc229075e1e82124c6951bd907b6162834b267d073e1d9877e81fb17a48f6409783de19cc04b81ba81370da45624097810a4b6c66383cd0eea1dec000809705721a1c925809b01fa0ae4307817507be08ac8858a1107461bbc2fc81fb0c4a447207ec001184231a461c82c5258e351c5f78b19026609243eb88170eb20c8a04dc085079a025c15c924b00024c0c1b88d4318722fbc58c82db18d1025e66392db079a16d4000851d0f6a025c1ef82b307f20d1c04d8b8b1a86351c9cd8a190d0a1dd40ba83cd22161bdc2da8001230607ec0e7822707460a2c07e90af0326003c8d841cf800230e463482c516320f640b783af039e064c08482ed10161f4c40e856b230d073e6348b1907b20a9c04a92c31a21026e30781750d46196c1198bad052203f48578193000e1d4204bc7b50a3a4b6c3338cc70dee31a46108001171630e45098a171a862fbc58c92c7054e0ebc11482c502de03046f38e3b0faa1f643fa880b0f42200c96f824705da1dc43b9827f0136025c0e7810b03d91ed61e6924b052e0acc5c58d4317de2c6411480c10f691ebe3d7824a8a3b331c1e69303115a147461086f700022e2c61c8d4317de2c646348d27054e0ebc11482c50696044471d92928fb71f5440682ec8f670d2c176451d879a22b4981817507ba366414b8b8b1432350c5f78b191a4e4e1c060851d19f61dd488582808ce702140d68ca085bf0f34140c64124b507be042935722fe02141df8001163233e4981837103de0ae41fc924b079e0a045f68c371a82319c16dc0c1054204cc1a59358850305bc000876f17de30e463480c104920ecc162813306961f543eb87a1102e0c84137935883df352404283bf19f24c0c5f79387171608a41db800118721dbc5c28b1902de350c0f78c69058a1e843ea824883df0efc67c930317de000461c80c103de1b243378229076e0dc40b783dd249619cc14087b90faa03d40ae8196850308a41db876f0fee1e8416d90fc83df19bc11483b70ede05bc3d98281100220143fb88950fb6) (ReplayFast.packedGroup 6 0x7a416b83a306e20fc410142f391d609542888a19144a0bcc3cb892685e723ac50c81ad144a24d44758a19144a0a7416782f28ad7004c00c88eb25b6286412a81ad019e17c428882350cce4abc2da83cd02ea1dd400e800b24960f741b2829707460b0c165856b012e049c0c980950d7223e44a1892312c227dc0b783db018208a41d781111b62434a35cc8eb25b6286412a81ad079a492c1b283dd0eea05d42da92af0a2215ac005801d003217c411a83a30596025c0938193094a25342f585f10d72004c00c80cf238627c22b5c0190be208d41d182cb05860a5c2b5489987b62262489c7d3097115ae2b589450f2e250a2b5c00b0bc607a40098019019e16dc48988f91246258450e816f07b603041ac819d1b8615aa489c0130032033c48989358f2e23f2489c5eb0bc6195c223847f08060bcc35580c7059e473c7c184851f510bce3cb89e484ab23ac96d8cc70b6a0f340ba87750be2178c00e85f50d460ae4489819304aa097c179893505020b5c1d183ef0407004c2f58203001615b249ac4030812148c96f42f3a5b60f342da819304be05d448c83ef05e524668e883f8922723ac96d85f10bc61a8c15c83cd0312244c8d38405080613bc239491391d64b6c2f885e30d460ae40098019035a033c00584f300fe246449a89b105422cba475d2db0d260f340d693cf143226d44ac8653255e16dc50c89191226269c4758da7126926d666383cd0b6a4fcc0c9801d00160bf409388ad1232194c2ae89b4a7f71a4496d478387961a4c3c152bd87964af29fccfd91fae12f47b04cfd8b6233f28a0c13322814b5626692d4a7ef16b43e0c69325e10ba63e082e8a7eb00740058120907f048429344f78b8205bc27b883f27714fce0058019279e4a2405b4e3b8806102471d53f1879a064a88cc35f22310c261dd8308a7df16c449d52ff8b5a148a957c77502ea16d487a430985960d7c184522f85960d7c8dac3dd067540f61b7903c90b333d442c87c6a247030c0784e238cea363a483d3eb0ca6241a67ec40708064bfa483ce2327d6138c9f491b5002648bc891817502ee27c44eb890719fa236a917c775245d46d63ba800b236a48ba711c919080a100c71184731375388e20193e90b4e101c9f784af0032002c957869d016606cc204877502ea16340398a251c4627c29f7c91913764fa4202840308e601cc9f781b3144a27c42d38e230ba54fbe0058019016a1014201847327d2169c2e985c50be2178c9f786a3079606d411091a78446086c8d382609c4713542e285b71c454fbe9f485a70ba617146ae81b4a24f0abc89353e9923226ec519865527d14fb62e18542a7d724644dd4e23934a241c1548e22a7d328b43c58a24a7cb170c2a2531fa10a40d41218f389c630f7c71852f58b4e46a62e185d2a33708fc06c49199232111c8d45195944a1e744d249199232157c5164e1d8bfa00cc11f8e1d2329246632889189c5f28b46b9c78d146535c6019919a9adf28943c88a329233111c71784f1080610146b88e2f1232112c2298d6f245d24667178403080a35c448c8d73245d24667178403080a35c448c922f880e102491752d1857e4bea957c5a5263d48be2e8922d8b9e1632717ce2f080a100c9168ed5089e3b5a916c45508963b82717c4591c5d475e16583c325a14756719936aa353004c005807e8e0b0eec3824e378aba2872719c09f255d38be202840308b6114c8584329865248b2715c65b0cbe0a42705c5dd0bce1a8a6e8c5ff232936ee01984129b6b169c97a4d7f8e7e150a6bacdbb1b6a0c7c6e84d6599761aac66b4619841618624c5c7772725186610c8618930f45cc6bb46199c16186230fd18d2351186630f821b0386085c306898b0c32261a4c5cd651ad20e7c1ca839b0c4e189419e8d85051a38dc6bf49879c2a35d46b287790eee17e44c38d851ae2188c02d877713161d24917874a931735a41c683950caa0fe44c549879aca0e541cd8731062e0cf44c34e158ef21ddc20291d49c1705a430fce0b1c52186430f86291c55187e7058e290c32086c6b6842d042e189c3128e151c66475c3f888470c3d382e10d8d6d27ca38ac2268e0b073e0e540e182170c1a38549f486430c4a0a34717827517814fa670a8e0b0ef20e7c3bb83950bf24fa41468e2f04ea25329f4d36f27cf194c4dd53e58ef21ddc0e184050c1a475271bc31704ea2e926b8d3e51ae2114c71b53e5889611646ba51d79c1638bc8eb8e2b00b6382a30cc7790eee070c20186190bf1424e7dc84e32125465611f91949e3b057c78e52b98c2a4392382c36d12b1180628586010e09482e1cb920a859f031c16747a9878e169c3d4519b8c0a466a29ec53d2571467e02d827523ae467c15553e38e86052a8d4c6232351175e019850b05c6175c35850ab888242ac9f0c2e71fb14f7e3be8ea699cf2de433a8ce6a7bb170c96053a587764e941fc53db8b5614828cdd19b082937fe0078dfea07f0ef481f51a787220fe2894c0330d6244a420a45d7a34e175a9ecc5a523de174a9ebc3c10f054cbe2d48192a1cb168c8725047a65e1a7c3bc9046a7ab4d2c906819aa7a735f490688b8a7a31a448d553cf878247f29e6c62908794aee06392ba9c7f031c71f53cb9dfa039c731536d8b3e4db299bc2b1266d35061e58d4094830f14520532587624c929e4c39d0046)) (q (ReplayFast.packedGroup 6 0x2cbc9da93b31cda039c78341638142027c526415d8046199c6d2415982b23a5480881631f8105660ac8e8302ba3f620acc15902ae3b32241c29109060a2a6e1c00d000602d209dc13b069a1cd41ec90e690b31a746f645bd90b21202263c5bd09a210bc2634db19c26134c95048118c1220426d6d349000e464a6d5c5bb09712bb604e8c9b2629202629288090a4129f62d385c30ba646ac38a90e50bd64b040228aec84bb0f1c3c2404fa5764612013c027009e29f40f9425384a609741d1431986320c5482a4317a0160c5c7fc4a198bce0d8c16585e90bba28626a0c3cb10f2350442d86870bf1196e316885b0cb604aa6d4c22b223a0e141314d9b80d210fa6b9c65b0c5e17e26b7c0ef21ae0612257c419015a12ba6b2c5b9160d33f60618475099e1042633c5c324ad2c060208e19085618543c4408b8cba022c23e400b80162c025ccc00b1c812dae00592c68e33002c38c413d801604f2519c00b24b51c36005870c83c3002c0f042c980160b22516c00b1c4928960058f5883cb002c0f2491b8016246a241c00b0905287600592d29433002c6e54a05801636b23a0c00b0e8127ee005932293e3002c99549eb80164c6a340c00b0d012796005913a93af002c8d749d1801646824e0c00b230504ae005812a8bf3002c2fc401f8016007a48cc3bb123126ee8ab85e708f926d68ae800324e126c61b18b6a92df00ec212494d81f647aa4a1c7770af21dd42c387270d4e18542914935808a4e1a493c7790eea181c34f42e58c32249c6fe8e0705ca3752493cde905c60b9c6ef48cf8c32233c6fd8d9b0486387a483c07f006e064a47ec2db105523ae1738d8c919f186447588cf1c0523ae11f823d1b55233e1208d928db3342c5f386ab1a7119ae6b28bc08beb189c3a445f18bba1d222f5c4fb0a41178e08781808b5f002c1338263010e454a258c39707120c120dcc00b03720092256c00723b51026644879b1a01101e2aa8b7e8017241c50c800b138219ac8ca81bd079a47f44b741398cce4b6a00ec7431285002e0058907143235bc00e813880330f7400c440586be2daa17dc3df055e4472009cf9520aa09f484a400b8ca2241c50c8e2f00260af4483800b11d61a4c9e793d711fa0ef48dc82fb0191100e15f924a84070f044b440138026241c2018203078225a400989070806080c9e783c1143215742aa89fb119e16b49804203920e286409c89071432100c00ec0970db100661af927e8027100c2da890711d6004c1df80190be2178c00e800b10b6331c35184a50326049c10182fd1b8d100e00c890714324fa420284e50ab626ea009c403002610164838a19003213bc7178019120e193c27544038806004e04b84050025100e20285af0be2178c20384030d4212d40c48e3a880b241c47585af0bc617d420184090a42148c328811d0e4d004e95783c11362241c50c82030566004a12ac3c125f504e65168797144900664838a19080604e400c8405080e12bc2d88a1c80334fac09c8907143200649e789b4803304e400580190166101c20184ad0be2178c35084b1080e04e420184ad0be2178c350890704060acc2038139080612b42f885e30d4226c412a83bf120e2864009820289630f0448389348027492c0094405880e100c257894d096104e69f58907143204e4329865508061014239821b088217c42f186a30bd6002c00c8221016e38dc7aa89cd0aba249a4e6c243047a423209cc907027228624d8c775120e28649f589b1136b193c71749b18eea4fa24d2c39f136117ae2f58907143125be00e800b00320f342da92dd251222b40938da8919f273446789271b1e27924b4c2bf06e20322498c5b50e2a24ae093819291b7386c9dc45eba6de1b4c5cc89d709b217ac00580191256270433592db0fc246ac46d80b512de4fd4502809f02263c5a495d36f1732275c00580191256236c05a809f12d224c415e83bd04ca099c1c889b492d3100c2f5936f1732275c26c8f4b1ea619d451992f10b5a281420693e6925717244758a1c91ab0eec88c45eba6de1b542f589c10cd646ac36cc555140919ae4d2879b145917ae2f885eb0d8219ac9b786d525e216b41e093d712b20dc41b592de8cd72e642f885eb1ae628b4360866b13ae27c498183bd077e319a335c5eb0be24dbc36086d917321b0c4f589d11ae628b42f1801d0016100c00c9303077a0efc1dd80bb12562354090896903d2028c6c7810d0cd63c447878e1d1e29319e46d8e2312612e669b786d726de33f450ecd730ca228b24fbc0c105363daa4e0ca330f2a26924a6c5f10bc6253435149b584320fe24d8c61904c5269e1da8b9892ff18641cf838d055e098a4b2c3c107f10676722819c92c30abc718494d8b621a824a2c2a901e9250e1b492fc846b0eec11a4935a606080a491c84f099523f61e587830d26319c96f48f98796216a35cc3e9242915ae2268fac85e7194c03f425582ea16cc87a423586da0fe209cc4d909a62702009c1ad07be05d400e85f505660fe41b591ed0746089c5128013003a052c2db8797124e23f44bf896502660a9c0b783d9230e0b141d78def0271080e4758a1904aa15ac51282f304061e5c4a24203803217c42888235079a05d43ba85e3003a002c2fa820285e70954288856b003217c411a83cd02ea1dd42f1801d001617d41798203a5ba) (q (ReplayFast.packedGroup 6 0x444a9495792ae25cc4bac3f326b125ce2f985e50d42002400882f292af0efc004801701660eec2f285f71e7a0fcc83984a10e4e37a43af909092a711c403f49518012004400b8175016600924a0c1c703920ef49ca9391074524ce34e83cb272924761f083c1221523ce2f985e5038e070c388869f04d100a61de8009038e070c00b82bd00524e52462c10d118913d627a8a2e91e31a7c9ca48e785460aa449048b78012006c0d98120916b0f8c5e647538182250218ac0c324010b960be8279832a06d2026c04d0bca00240e3801b0bee072445b81b3024209e4396875307ee0fd41f8831507460b944b54753916e15b61b884a1838a002400881c30ad909e600d8009116e06cc09081b1009a071400881c911ce05344788279115223cc25088e506ce46d2250c10d069604dc1b88fbe84f3006c00881b111ce05340d9865509420fdc1fa891d04f224ca250c0110362195400d88e7029a168c0d98951050222d43a985830942174a45ac3cf07de09e445a898112f216849e947538022005c068801b11ce05343a949518012004403f83f3123a24cc099834b122124ce4bc855112e51d4e004801100fe17b40e285f70502442c3a98983026624ca250c589094200e2499cd751be203846af491d838a07248da49119f7e059474748f180360044473814d002e238c4ab813501a2254c0618f5b02ce0dc47b648e78b46170c27d88f10ba6239c29148f18b86004400d92c127c6319a473c5ed00224592463cac90312462245bc8b71341230637b82ec916f013451787930ca22882405c2c5182d13d63c98a208703168c2e94323821e044445941ef83de0c8c7f384571fbd0c8e22684511fc107be7408e7f08923a0a026c1ef1c460f3c98792db198e0f340ba896b0b4e0024008801b024e06bc0d98193012a0c8c45b804d11ce265c0888381054224cc1f1814b12e204cc1c9876b1f7d0e0604a92c3131d013648186f70b4e1dd40088017009a174c2e180d113da00442f6913306aa04443b593f8809b0d5408883a7012a199c1e785f3002e13242e784a508fa163427a8381039a01344e489bd05524b0a1c0c80b101a1f4c4158e1307da0aa44ef404d8b2e0f3c1c082c5118225d44ef83e30552013449c48c182de17046e948b791e226444fa82a925862762191c009002e4b148fe80b683df25ac004801b024207bc0ca8323116e23040868775038e07246ef88c71b1206d41e083a307ba0fbc13c8976918f027404f891d0a22270a460c3b10226377c0ca85a70eea4de42ab854d0f8e1f4c0da83c11aba231c2e185d312220654008801701a223044d44911836a17cc2f281c70386138c27486a304c225441f88315221523060e381c91181231e0ca81c70022072400b80d113b623060618e131b5e4efa191c5a70e2a14941919262916f07bc0ca801b001204844b585a70eea17cc2f281c7002207240e180171bbe244446281110aae153445b88c70b86034446085d3036a36bc27184e90782357435183a307e20982488c097036907be0f788d691d322ac05088ba864737cc47441ef80360024090896b03de24441918ddf038e070c0da898907820ae4130432392d6006c0048121064606c41c9834703920d544b88991091a15344c949898be617940da8d5d0ca21a8a488c1ef0386377c28889111b22169c3ba81c7039226240da834b07824bac4724989801200442e281b10ba6138c03f8355021a262403c8e4a922302741aa88dd0362243a0f7cddf0b4e00240f78323021a3c4c04e809f13a6144446e89110b8a23b627185d283df2d7c0f788e98b4e179400487150a4a376c293857d084e13a42e941ef96be377c1d88775038e07240e181ef013a027c4768915138605dc1e590dd074609843de81b1079e0a5c41583ed131907be2f2800916be10ac0868ddf1e2a19540868009002201fc725807911d226b40d883690a1626240f7897296bf377c2d38009002214446eb8deb0b8a174c0d884e300fe37cc488810d1bee392c03c8b5f131137de086821f1e21244604e89110aae24726f9d1ab0e2a127c2934deb91ba23dc086809d054e47847884ddf8012005c05985110e21123e2478e129bbb0aa41f64ddb8be6179445691ab07961a8a6ebc5a7151a139c34892cc9b2336241708d909ba711d494149518012071c0e18017036a02d41fb82608647169c8d587150a4e14940aa926284f338944b588d7038e0c540e4801b001238940908323021a377c1d183b102da0b140088dd312a20f3c0e28fcb1bba0f9c0d389491ec209e413987a11aa5374e6e983e11341374e008801b12a3052c7df813312050e4e1a5834f12a10c8e1a58e2512d50c560048011003605dc0ba8e2502420c8c0a58393062a238c0998df302ce374a18ac01b002205dc191814b062a37cc0ad8dda862b07140e18dd705c237ac18a8df69baf375c18a8dd28727006c00881770646052c00481751c4a048445a894f021a376c0b08dd286470e4c0bb81c50022006c0e483229c4b002400d81c903860c1c182871d0245388e0ba8775079a442a70fc9251c3b243437d89289c0f243408688aa9c0716ec2e08d109183230406188a886470cec191833c9bfb0e1419d4de9919a02744924dd59baa267c3c6899a9bab1e543cd8a269b970b148a141ef869207ba266c4cd257d36963149130965f) (ReplayFast.packedGroup 6 0xe946ef88e511d2239c2f685e511d6138c32b48e9838e1dd41e081c91bbe23941f883a30b061fbe2d385d2874b377c1d282bf11c90e960a989a086a31fbc474415387d2239c48783c702a60d1c1a8891d03690d461a8897d0692258a0a9c8e1258a054c48783c7074a238496288e702620ad449283ed10561ef446b892d12d602748cb492587a6252248ec38511ce17b40e285f703920cf419d81470e91243e47092c511ce04c42d388e110b61b7c7bd921891c3239c470490989b623fe91591f891f70f8c1a248eb8be617946ae82b90d451b5636a86df051d239e3d4804c91cb071c0e183c104c20092471c1770eea2472470ca210f3228a246ec4d909c22722466cdab01823912462c1c903860f0c18248b586b60d3c4be488d86de0132412d2ef0ba50d461ab8351129d1fbe04e933c873328bc3c78a28865b16ec8c3431985320fb20c9c27d04ee414a05dc02513420c64098802506de01340de8009002e02ec19683cd0b6a064c05b91fd010a0c363ce8a2081770c64098802506de01340de818b111a0c3405d832c861b0c64098836f009a0c34196ca1506471e54517430d863204c4012836f009a4dfa098c31902620e64191830d004a0cb40da811d14521564500432d865a24b44c183a9035e04241a386ad10561ef446b87ed813a05fa196ca290f360002186ca2912a20cb43ba8399078e442c0e481c3061a1c841918009002e1fb42da8193016e0f1c3cc91fd14411fb601281b507ce242400480170166235c500892d013a2952196ca2f06320d1c09883230fda24944be86ad105220ac3e987bd1b9e23343ca8a0d035e0cb23f6c78f06451ce639c8a270f32287a39cc78f0f26286a374c22308e5187e2f685e50cad12861e2932e873304c418c802506e50cb647d916b13c504c60988323804a268216ec323118a2552098c31906c2128409881530012006c00b892d0f3628544b581af0166235c090809d0731054e151892c826304c445a8908826300940da83470262388c0a982dd07aa0fb441487d31c261e3c4f342dd9c461e3c47f4131868e004400b83cf06560cb41f1892d14a2033c414882b0fa604c47ca81f3920603044a4413187c60f3c09888e11c2624e2098c011002e0f8c06783cf062207144b5890302de4ee406082dd1b7e3e1409882db0c4207cc37487ef104a1ce2250c31906c20d1c01289250546128430f88fb07aa294441488fb07aa1f4c70989e28c3f0f940d78e231baa2832250c9630012006c00b80b31bd223340908399821a3c4218cc025134223742509359004a07140e188e3069e0d6c4d9865308de11a42388a1b06321fb41cc861f20a51fb6841861f89aa278a1ccd191240e187c26a87ed088241ec41c854d0731238e25088dd26b200940e280090022070c03f88e50ca611bc234847114360c6447148e5a6b200940e280090022070c03f865308de11a418c906d20de40c482686050c46016c2ac855324be36ea471d06d20de40c48268da320e123769ac80090022480a1c9c5b527e10c664738997054e243a18bc393129e0d544b840bb8012006c49840258ada237405d802507be0f741f085ed0022006c2fb874b125a252414d814b038a0dac4718319062e3ff218cc31f06324132471d0770632402a46ec02507ba260a05dc02507c223ac1ef88e111ba02ec47183dd003600440a5829b07c20f74472834b038a0fbc82685ed1ffa41d418f90770eca483a475c02507be24b41ee898307c2004400d814b02660b764a48011002e033c4fb40bb817628bc16e802507be0f741e7876f11d605bc4b5892d130625241d98229058a1e843ea8daa91d700941f0890285bb0b740268a1481771bdc16e8cc70012005c01283850f0a16c405d801b012e04a41ef83dd07c20f3c496896b1306240c4a489d311ae28041d782c502de08a495680a302261f1c6c5881c85bb0b740128a290dee0e143c285ad12d61bf450048d192fa1bec4a748cf91f61bec47142dd945e28a437d896a804b0b744948025116f22dc50a4025804a1dd451748b78f1a28a216ec92d05ba00940048017116e06cc05988cf0cce23444b581c311ae027470888eb1b2523463ba896711a202740868d8c92530dc40128921871a0fe216ec025071a4da2012c009038e00440e4801705ba0f0471183a300460094333878701751a86236852685bb1a840e3801103920fcc16e46a192ae1a844ba892112520eec4b98925009a1e4448f497392520eec2f285f70eaa3874393897292eb0eec49485e50bee194439389251c3e25ce1dd890d077e1e3448f88b71c0e0d647ee46a18d42255a16ec3a302ea0b7401246a1877e0eec4b980730d420b744ba804d0ca219544bb88d1141e287c4db809d262a1374153938292ef17cc2f685e50bee19bc505855b135d25d62f285f703861c9c4ba8979130208fc4bb8f289303199c0e18977193d25e60e18243048240c44bbc77d0ebe289a4bac9750486090481c49759e6208fc79f497392ea255e0e381c912a20e8a4a9c953144e259c37e89fc92a7254c4aa86f912c5254e37d86ff13f11a86011910b12ea088c4a98957077e0eec0e186a101d6110411e85e50012006c2fb84a10242381c3938de91c3a3faa350c2230012005c05985f30bca004400d81c300fe0484223865308de1a847a68f2f1e8a41ac78c49538012)))) (q (q (ReplayFast.packedGroup 6 0xb9e52e810f1829075617381d48cb71b9c3ab873683ab4cd40ea461f8c1e197402b4009801223aa2fcc00911c917de00488cc8be700246b945ed8012196a2f2c0091a8116be0048a188adb00242d7452980123852255c00916d512a60048718827b002409e4485801228ca1a8c00906a1078600481e08593002416441e580120792219c0090de90e6600486de8647002450e42dd801228120f9c0090e81071e00489fa838b00244f841c3801227aa0c0c0090d0104c600489e48257002443340cf8012270205dc0090255015e00485f8803f002400f404d80ae4822015d21f0f0900a69878126804b16a42e9401b82b6059c7fe401182b605947464009802204c4004801b0ada0c8a00dc8b70013004400440178b8644ca004c1310176002400b81b30051005e00b804d0731005e00481310176071c0e1865121be1a5400b836b0731005e0e38131017643e400b9221118900260c08131017608dc2f685e5038a002400d85f70386009416e802b044a195c22381f30e4e033a0f9c1c5038604c40158433044900ae09880bb004a0b7401581f308670dac48a42dd826217cc2f283c9016223c20f9c5e50bee06043938131004a187c223802b017608dc004801b019f005c05a812108fe169448a83bd07de4e5406784a90b0e14a416e4025826202ec0e3802521f22472015c1810bda179432b846f0056009439c402b830217b42f281310386195c22380bb0be6071c01581f30e221a7c93c41f38bca17dc3938131017608dc004801b08fe02c441f82dc805706042f685e50262070c32b8447005602ec11b85f3038e17dc86f869f08fe24540d88ac7086607cc0e4cf79090a3e2a0c0c131017617cc2f281c7003607240e1804d111a12ac6bc402b826202ec2f985e5038e006c0e481c3030200ac473804d111a35e432884aba1be231487c871d21c61a7a015c4ab026202ec015832309570604098856c830304c405d891f004a0ef49ca8925116e377c01488f3095612940c080cf0b02174a0c0c1310176247c1de9395004a249445b8ddf005223cc25284ab0cce235c0d880952496070c1ef83ef1292060470887ab0ba61bdc3e385b7274a1f4c4674925836622de00888b7145d247e09880bb073200ae0158914923b013439c42dd8bca17dc3938009003604840e182dd12a63f242428fe2804b04c40e381c32482009236ec6dd25b5246e1e3872a921f1c545a8490d814646f46b148d18b862a32098c8d1056a004409882b311a3243415c890f1229233e467918711a1245600881308e731ce44cb899f0f16266a487c2bb12190c8e1918a14921b0044487890d03660afc042891b145d24360088a2f122a2434042891b8f22288248ac2bf121d243648783f707ea2434514878b057e2882487c2c1002219441ccc39913412436712804c92070b143d048fd87ce054a191c323134123de0ee938491d70f0451948e5819a032c00f813d1425238e16892f291bb189459f467d8afe15f48c4867d159123362d6871523561a2c33f8785070e18e48d985f89197167423a8570917717140da48b589f64cb2459c2b1221122be271939891570f349cd4151800e000c0a845b3939a3cea1a8c36306a10c5e269831684a7186412944af8b6612ba2f1c59b0bc522a61c7920a859f0a74167488f8b4646a20aec09502b91d4e1de9370880b0f7420245eb8b4617aa24ec03d129909a61c8826881171274045470d871a269217cc6191bf5062e17c818b02491bd63ba92748dbf36cc48d432587c60c9227ac17523150f3e1e092e886a30f8c386431b876e38020f2c36303c90c361ee8be883db0f640f64269873e289210ec2d30de9069e1158248831b0a6c466402b879600aa0c0c0290542287a0a9c775267504c627a89a0819f2504012402b8d264e52008c1310eea054c1e58011221600ac15c89408023054c1e581310386005c0c688e307de0fc41ef83dd26ea239449980cf010a237404a9221118a069c00882a1119a240a008c01b0022052c63788f7030245044af41a787be25220c6c153079604c40e381c3043a1a4c13492db1bbd054e004801702a602cc71181a7016e063409891fd043b087404241a787e20092067c011002e069c0674153861a054c098831b04ae021218dc30d02a604c410e825784ae47f218bc29b018a223a186c13111c623941f88e23036d06063a988f682a71dd42f985e50176054c0c083c111c60fc4885857b25e21a8c36f82b7264e294a12bc3cd0379060605d85f3030204c40de421d861a26820c0c25725b5054e05d8131038a002400d8073043a054c08489d30302000448f895b0242028471183cf07e226540dd835507ca068c1f38f1f1e6636846ce8a5112f624f418d88fc83030a5c098859109b20d4407b87b90f761ef44178181062e06f445488aa862f04c42da8e23079e0fc40dd83e5125a268452888b512760c5a1a8c0a11259054e05d821d00e60a5c098815307260d4445780f71176271445988dc9177136426d8a0911670afc0de48af86a204c43dc87bd117622bc4ad890d262a22ca45dc9c5117624542ca93c0915f1ee43de8131074a22ac0de88cb11530f044718dc7115222bc470c5bb1b4d0e961d8848082a707240e18f2c8263239c0a983a5258a4b6c36e8130874b23841d248e985fa0dca1d2c153036626820a9c1531342) (ReplayFast.packedGroup 6 0x10041ff8905130a05bc92e9186824710442dd876f0b2605bc40f87d50f221e342dd8195024636ac0dd83bf085628aa308c58d01164b6a2dcc3dd0a730efc96844898b6a13ec390811d0a4911762dc89ee8857461c511894b130a0d9c4ac43a1879a16d45808393008a0e8421586111155104648287950821111637b8cc6882306b44d14187942e048e0918187140e15444dc43fd855e23521bec10d03dd048e091837d1345048e091818703660ff426b89b887fb048c2088d5d0cce061c1fd83fd07fe26e446c80790b3e1224428884b08b9104623f8411146223641fd83ff23a9048e4ea81b10b8616942e984c90246111445e8544888b061c0d884c9036613ec281886107f60ff40af815b02c2111429c9097112e3f7a29cc03b270d11161fd83fd1d02468c76a41238b8616942e984c90366111429c84fb0a06234c09181b110c1048e1fd915d0006048c0af815b1cfd234e031915c8a73061c0d885c30b4a174c26488f50a724aa446948f5830e06c42e185a50ba6132400791570c66234e45e85468a7311140d885c3151a16942e984c9144614e423b849707f62184096815f02c2151c76c8ec90c661b1436783f70d6e41fa29cc1b10b8616942e984c90a7222f609688608a73061c8a285c30b4a174c26485470c66455c00181b10b4a234a222c187228a170c2d285d3092a499c45e8539088a18cc8ab800f000613240d888d390c206cc0d885c302be056c4698121245e2614099890491a7356c6ac858c917b170c2d285d3093e132454681b30362288c430812d02be056c0b087b10a8e140c8d18e851cfa1b3c1fb8e7a90c30ff41ff8905122a27ba1a1d34b0b420d0a208c8bd11a6167c4e7437d86fa157c20847b18b86479a208c86108221ec2477c5a309f61ea453e87151011104620885c5151a27523d8c861030e26e4208890109a21ec44778a8d0b86154447a4901882226fc54685c30aa22772430ca23123a061c4808860923b06bc48e8a2b030e26e44c28551140e051c3a187710aae280a48ec9ef030e26e41a783d10b8a05dc0c389010552104403c8551140e275446c85a507560fb4415882f0f7a1eec9bd80f7128a280c04e80bf018a13ec497894b07ce08ac156913d0516444c88a932913a1240626f84d5135523ce3ba911f235523c621e843f0bba000c21348c9884e17aa45dc06d22ad104620881871372135c430c90513de1ec61ea87b0904718cc1874411830e06bc4dc841111b11ec606188c88823135c494437d830e26e20cdc3ab06aa1f246be418790461ec40cd818709d2138c45d4187830e24140c3841110c20df448081af11a52186208819b07d2061c0be88611202169c41948618b8a1fbc43048bb91e624a44ea48618b8a10442e985a50b46273c48e89fe906722ec2e947b1835e2362289c8330f624b5c1f644918f7a436a208c8f1082224c42d0819b07f610041ff8a0313aa027c8fc87cd0f96043c42988610a261df42484931830e16947bd8904925b0b2c246441191e2168c2e981870b8a1042463c57d0afe231a012c5c3004923c60c388d9035e2412461c8530921208e0c3890488230ee42d0816d0ede10041ff85b710421f1c33e936b11dd0df62e287ee8337061c4d181b11209061e20884e30992066c0c3816f125a268c4ea88c306fa3574333882311e110460cd81870b4e0ff41ff89a30ba627bc2e180c3140e04d467e841113aa13549e78a2292530fec1ff91f90b3e38ca464c3fd07fe1704494418793de0f542e0892d03360ff41ff80c31c261f543ec87bd0f5a232426189d509aa288c54691fd0d22375c2bf83cd078e1afc04a88d912da061c501492d87fa0ffc26488c313de030c494d14d1c2524969e7891fa3fa0f340da48c987fa0ffc26784c2904710041ff859f013e4a0a0cdca310336132427184e91186275451187931045066e518891f0336168c2e9857d0afe23242d0859d11b2231c4ea48c9923e28c40cd85a30ba6281c4f785b70ede05bc20083ff0ae21f74436419b8ede05bc20083ff033624944f988c90b322e7c3e388210b822772492c54d1405066e3b785a90366174c2db8a03140e268c2cc813507aa066a48fc5c30ba616a42c7888f14621dbc0b7840107fe230c41087c714062e7c46c419b82de10041ff85710fba066a48ec10f0b1e0fec1ff809f26da1f34429848b099e27a248ac0c3082123ce47984cf09aa272a479c9bf09b62782411c76f02de0fec20083ff0b3a208442684890cda26640d9882291db169447648c38b8227ba411c823117b16842ce88bc90471dbc0b7840107fe15c441187d10f5a23cc4df936b118523ce1fe83ff0186130a478c1b311b123ae2e392c091cf0a9c04e86711ac63cf43e683f70f763d140b480f691cb239406280c1160523965e780c3159523360c48bed024d0bde17b88cd11af1e543cd8d50919b0bdc4668cac919f0b240d548cd8f1a32aa462c22b070e0b4413188b3007e007a45bc3bd25a122366be934f1b95207e1ff8401103d219e342805690ab0d2c1a78c0e907f169c3c445b3a71a16ca3fdc76b0c4e0ccc9074741807a48fc0914289855a21a2033c289010e019a39cc6db22351cde24f93568e330284114829b0ff60c6a388c29b0452440c42a831a8deb14cc297900e8dbf33443c88cdc8d03403c297901485cf0b9c086811114fd)) (q (ReplayFast.packedGroup 6 0x1a2e9a18af71a6919ee16e86e28227185c089867b123e185c38185a7022619ec2738f7a8cf719ec34581b48cf71a2c30b8703022619ec9628873258a24cc2d38c85169e29d464583b50b3e358c3e687cb10a6203c7048667047e1e0442d86f7078e302c08682ef06b2194464b467b8e06171430b8113258a1a2c05c88590c2e169c2e98617258a13a46798933154647e43e687bb0cf521664998c85169e29d464588591ac6133c3e687bb0dde31f427482b51e75216642c8c85169e29d45d58c8b0b3e2f62345c6170e06044c9628c99035e1a2c439c2a317051a2e3458872918b080447d487399e6342c5898b830142133c95b467b99e61bbc6654113822634e21abc355021a19ea0e6c357138e4a4c3de83791aa5044e64c81cd0c2e231408985110d160aa45518b83013a342c9618b129067027496141139932258c30b8703039a326446281130b8a05dc15485a70f5208e438a88ad235614444ad8833070a199c3428aa317061324479849f013a13fc2938109024205fc3e687bd0f761fe441580f31c4202fc1bd81ab07da05441a381f30ed9044e4b182a90f5214444ad81251a422a8c2cd8b83013a253c3e687bb1a1630c426a811306aa066c48e887319960da42718fd892d7138c20b8472929f02744e3817f021a309a462cc990e06185c4a788c512c5073669c81cd1932258e3cc8d3a839b34e430b8703193225ac67987a912b60aa44b1837b06f22a8c61891f9021a0d543e687cb0ff2203c4aa81cd17061bdc965496385522a8c4b18c3092d7326430b8703035e23163d482a90d16231461887d3074e0d546f14967879622b24b1c59f0335253e0d787039a6e253c30b870319321e6c69d93d10ffb15546904703929e1c0c0de47bf84160a3a381c6170b6a4b6c95e866719321e6c3818b83054633cc3458b131a1602846d847038c2e33cc5c18d3b09b20a8c1d480a1038a342c26588570f7e1ff49c480f304962f9c05f822707ce1ad438142458fee0e9c1e98229048a0b6a4afc0ab003d256e1d583a714c5255e1e692dd115a049a4aac0a10ce2092a4a9c6ab23a5254634c868700ad253e69b894d99321e7469c494b8d56133249ec3e325c5216642c893c928b25145f082a716592516150829b170124f6596829f169d06161d881849203370c8d8409992020262499c9330142027c522493396ce027454349158f220212482c3532029239e0ec89188c2f185c69e48c59626384c685487387a231823d1c77722dd1a2e1ea8b128c2f124430b878f0d1502b605688728cc702b43d1461789221e4c69c4569813e2312248c915193224143298905104212442b481b11546185c5898b831b9e02743e687bb1996342c03c84d12245185e15b83bd0d2a1d4c115821904c512462b48821120a06c455183b902da1dbc2488b1317062f9c6e783db018208a414d87c7103a1f4c16188e707ba0d9430b449189ce06c41de82bd0d2a1b8c3128b130d82198c49e826709221f52482c821154624cc4a28904929304b4159836524960e1c562494583622c4c69c8d0b0186135475185a111222e0a499caa3104224140d880d501ae1b64589890112660d9c7cf893d0faa1ef40b3934a927b2f9c8c28d0a9267053c7b988f5826631822b4ccf30ad2208455188f5056e4dac3e387cd10a606c4589893d0fa630cc49948f599e64dac3e387d3036223d45898945170523d69b587cd0ff223d24a2c8e712830ef415e924a927b342c8818b82926731848b58d0a91eb24bc5f348e798c22f9c1ec8de68ad3241447a8aa3126633cc69c936b0f9a214c3e387d3013e168426d893d162615a48c38c6106ce1d4c35280b911ce2e0a47acaa3126633cc04f88f5162524f633693648b7b170406185bc839f166437f81ce927308a414d824a926706c4410493187ce06aa497c29b04520c6a377c0790ddd24a61ec8133021e4f5248ec079272d245641081b31931241669c878b1a75240606080c3179523d669c8cf309b634e45f38cf30542167433688c491b34a7c07848d38d2a02c48ec48c5818203cc3db87b90fa6213c95984b8834f0ac40d348c381624b6245ec0951c1d22de1f088b690c30ae481f485985464d4a410cd371042212e69e87911a71208669e878d0d17194469d46738722172e0ec90f90312246222ec019238e1012208c323118910062da87c084df1f543eb87a1102e09ba1ffc5c10d56031c8c2914b09990fee339918686870dec8dd8e20861308ac1568858830f1c745a840ad815a28ac2ae8186815b0fec1b883fb0d16061c2e58a0314621e4451180ad07c20ffc49783bd057a0fe2056c76f015a061c2ca89050b760d0c2088109021a25b438e830887ff1a2c51881870ede02b42ca816d08020ffc6e787c708ba20822e5c68b14621dbc05685cb021e0d0a2e5c5cb030d1a2e1fd80970d150fee4d181870f3a1e5434580ad030e16541fd83ff1462288c2d691ab10ca4f4495e866712da275449793250146230c3e6468b9096280a2fbd1ab0bee1a2c33f88518e7e1cec02b484b8aaa061a1a1c0ad02da10041ff8342886710cc2c6865d10b5123e162834d252502b6056818688570d541ea848e8247171c0e381aa815b2364091842a814f029c056801e903f182430388aa8b273b5c7d280e120f5048e0918593261e28c22c9c55d145510ae2aa8a028823) (q (ReplayFast.packedGroup 6 0x2c02230c55b0aba2ef20abc9e507c2034c2e484ef0cd60ef44bd83f9035a23ec2308dbd22be46dc090822309b21b0475f900302ae3f4a230c9e5035a17241de88fb12f6492c1f080d309de19ac07e84d90b8e29d40d5814516022cb427d846100fa275c09089431012149c2bc8463143511861f085c703560ef492583f9035a2cbc24e8219165e13ec28484470b8e06ac0a28237088213e42c9804113ae250c404857908c2286a596cb030f2e34648e18bf8960319ac56546c189b21b043cb8b008d832abc67f86c118792c6e3cb8b058f223542513ca270a912c0e5578d4d1a5a31bc2478c3c96030a845fc4af793ea2f440618acc95ab2c7c3cb8b228e4f191c02b46c1813e043478b422f845e1e5c3c6807919a908be03c822e886f188c21b422f99a61e4466c40fd8c4a251c4bd80d701fa1b042ef822f13ca0ef41338263007e19ac2e489ad0ca6086421380c908020624393852712ed2b2e2ad855d19b52b1e11790ea91b336ac06088d892571e343cb8bf2882315242a191dd09f624aa0ffc2e327c106e60ff841103720e8a514c20114512a1e1ef82af04560ef416b911514ff0bec35d928493730abc11583bd137129f64b081f9015129d601180390507199c141441185a608042084a638dfa2c2a52ec4fb25fd295630391c094a710e43138548948b15cc8f74a339f3603747a14a31811e4c22517c5e1222d28ae7cd907101c23b32514c7470681289e280874a9447076425890f8944313ec5118a2100fd250e4a1928e944b43bc92c8788944700ec01b85229443017c03192c0943f190c067421d8a02087250dc5c7027e275c50d4a1d8aea15cc42a92a90a89286e8c088a50a85238e0a088e2843b1d1410e49c193820892270d1dd1b86138250cc45909f126e689389b904c5285e1de8371142b0ae40644a038182280a091c12313d703044f54123960e031456740d3802a001c0698122942708b423e49fb941a151a335c9e5077a25ec33585c913f6032236fc5c90dbe335a270d23f0295134e26984e11a29283e3bb86890e1912a642884a90ed927de4fb8d2c941b4a1c2a14a0ba67e05a40b38e7a941315cc2bf84b4940f17748154a05834206da501c0c317a528060bc91488d3f197434f49ff9b8648e24fec05d22ed19ae33585b50c821792335c6510cd527ee1b889e493f315542ad8cc48ce71e4463a466b93ca19ac1b6897b0ce608d2335c9e50caa19aa4fbc7911a6526fe4e780a88cd7172427889bf0cd527be3c882a117f525ee15c89e48cd706b41de82b92606035c06a85c90cd601e44fb83bd05020dc41fc839112f6464c03f806113f241c47cd89ef215127e64fc879118ea0d2c62049f991ca31bc87e8f8693ef3afc73689ef1dd919ae06b86df0cd623947d949ef8d962392309c2670c260982295d18f225505260ff81490a5522962c388a50745024e00f895f012527ae0618bd4815702ac9ae8b2e93cb27944f789ea93eb03140608b0493d727ac4f9c5c905ed27c65d9878d17611ece162810d0f6527be944921493db193c66e49db87aa276a4f5c65113c927a62aa8d3293b70a7c4ed49e193c21e6c3ce87951a95277e4ef89e78f3a1e546a749e593ce27744f389e512ce277a4f3c79b0f3a35343ca879d13ca259c6a749e5a6c61e744f1c5551a5927864f087970f2232a24f0cca30f1a32924efcca70f2232b24eecca70f2e32aa4edce1b1b55276627d8f7e8f7f157465541e385ba0ac411583c304c6078c3df49d5a3ba02f24e9c1171591273e27d854300da479a4e6c55d1a01272e14f8bd4939318a42a449c58ee2263e39f898e93870f2c2ba85010f0a25e442d49c18c1a195a47ec22b11f926fe26984dd09c232da4decc87013e29da4dcc03f236d26de1d683ab156926ae10d8264912705e4449498d8e561bb42a1480b8692202a054c98d0152007a4d4c6871fde22aa330c66126190d4e4d58353135231124b8c971161126ce154829f17e126ae1a989aa935f05240a0801e935b076415d90de93570d6c1aa8c0293530d645fe492d86c624b24d2c3c902ea0e8c8d6822b0d8121562ba90c486a70d4c42a46898d361a2402b498d931a007a4d1c1a701a9268611582ad04c1136627084d309b2338217ac61905e9267e4eb8152933713742698cba925715d4281892a8c9318fc32480569333134c26c8ce2919f0f9c46749978a02151a4cac34f06aa30124c9c77111d618cc2554991892e0944597498f89f612a4428841f27b526364eb92049313137426984d9195d261611582ad12f5260e0558981806e0e4a052c127003e02941c9497d802a140c953497b8792404a4afc0a512bd25e634c872a91671a4c45949778aba1554698497585a2054a25bc063096d25ce11582b104c125c637f86f915a925b64b68b210f2e2c724b6c7910f1a2c6a4b1cb1f0f222c924adcb230f1a2c924a7c26104ca181c952493380d2007a381c11312660af430b83c1249624cc2e487030c2e044c3e085ad07821ff455188fb1a763484630848f186124ce381885891f70ae41b580c88e071c0c2e488fa8e07044c30b83e10e0523ee3fe81b686530ca43d182dd05191ff63fe8113036623ea48fc3ef06d64a3a3fec6510ff923ee69b88f38aba34ea439c00f0006049a3fec1130366185c0428859012e1ff242ccd3b0f2e34e2381c2b904a9) (ReplayFast.packedGroup 6 0x9ee02489e10b92092c2dd89ef13e616e450891870faa1f643eb87ad102e09ec18988e1080d09ee09983db0b7605bc02488e101822e5c5a08b770ede0ecc1a582c504f633d2508c8e1168d16e602485c913de16e44f9c8e1149927be0ca913893cb1eac6b18b9693c323848a849db955e1e5c55949cf98de1e5c63949c3987a1e5c61f49bf99fe1e4468149919ac6028c64d498993122e3c3cb8b9293131e443c68b8c80d701ac5828d4c930731d43c68c72930330fc3c68c4092ff2acc3c68ab492f706547b3409187821dd42e383e102ee13ec43285ad10b61e142c6867f08fa023c0488c29251d25b60d68ab492cf06b45264961814228d24aac55d164522ce2ae8bf8900f1e3468d417382e6201a0c9c8b303263e3c13a8f86928719b43388abc92572a548c28a3c922b0a6c55f490d813e028451f48cb85360a845c848b3a11e41a41398fb2915f0114512409393ae024a452c4fb13851ece153895489f31dbc4654419883213e217fc3b10f650bd617f82f489231dec24847398c0e1ce2418c417115d0b1e4f082c69023277c8bf4335866a2842381c3cb11651b0636189148cd70124381428984560a222fbc765102116be1f185ae87330ad41cc45d7876a2bb226cc7610bad0a661e983d5159d092e4cc829909b21e541258bfa853320c433587950532340c5928d1b0b920bdc3ca91850faa1ef42aa8d3323f22ad41898c4106aa0e9c4ed42998f3a1e6c495879d053224342fb855519da341c36092db2512199c45246c18aaa341c4f286c126e5243667f89e30e2a259c8d58cc71722199c4868aae85330f4c3ce879b1a9a25dc2d68865257a30fc5ca8355074e0a641f688290fa6461468c492b96462c7c2fb87bf8aaa2c32335c66b0f7e156c4ef83218c9e320a13dc32104f61e823dfc9f30cd724ac64487bf191e0ffc3358ca6925720c457349238f361e745f846318c622ec2418c4d904961e545fd84d90f2a092c1e98d031a3627945cb83a9053220c4620835507da20bc3dd869a90631e541e985c905ee0b6447d834f0d3620c452848fb988224b463a424b89b21e6c3ce824b17f22fd42fb88d98aaa2f7a125c4d90f3a092c2048cff0bee20d62aa8cec849713641e9879b242a16d41e689e525b6199c41a893b115a22945bb8c25075208a414c80a106aa2e8412548a5880e0ea4114829901421ebc34d48359a32164c34d80a112461ee2360c59107a6101c6c782990cce066c2aa87e1185d13666478c8913ca13646568bb50e222d5a34dc0a105364e2226cc4d90f7e19ae2fb936289b327942e480d709de323c5da82c10cd61364847466b8d56329a318c797175d172e0878c088b271e6c5ca4579972219b45cb44f989b22ebc1538b2689b30a8414d8b5288c34ea45da441985520a7c1518b30873f00d492841e983d2010c01f8392806b00d44c041b9845606e2141c02305064f22129c313036d08be3148542840f0ef415c924b0eea16b42c692f10f0a1974509891e83bb257c0c492f283931d1498e41c1a2c62eec13140d3903e195a024c4f9009102be3298aca809302bc4f280490ea60f7c157822b0cd60ef42e4924b21d20dac0e080d3039206dc61080b11bda268430c825314022a1a0e4c3bd04560f7c45285c703420b2494d8547221e18d417d40d3877a0abc11590e9106a0f7c249896114fa18c4103929b158e015a057c9e500920abc53a80af01a60f7c11583bd22e607243a9836b077a0abc9258a8681a727941de804904560abc925875306d602bc3f48a7507be229433581ad1372034c2e3854683930e8c493897e81a7034c49383a281a70dac1de86f119f249bc4d08207221e0bea057c3bd055e1d4c24989610c62081c56386b681571aac6a6406b8f2e1e346a740499602194c2e48049036e02ac4f282b91602194c02480d5077a14443358c21016202bc1c883ef0b96481430980d7024625dc5a88131239a10ec03d854900d6034c0b48e651ce2398c13a822e81a73e2478080e71ccd02be0558c21021202c40ba89e505722c04329804901aa111c1de924b0a2211fc33582370b920fe41a3836b12da16ec06b812312ee02bc5a88bb9082e04542bf90af01524b9c129843b00f61a6c8e682110a9204b40cc87d70f8a05ac0e48461045d02be61080af0d3625dc5a88bb9022a47344df40af816230846f68265045a07744bb8b51026247344e74049815627940d68511160217241de88fb07c2034c15c80491b7a0484667924b0cd62c6c58140498b8e05dc0d58145015243a469180af03b601f420c839f1322012444d8124845f24ac4f78bf081fb34046a8936b156502ae055865301f9055e2ae8d1881fb055c06a897b0b92055c07e866b09de08ba230d3cb01ce09d4785422f89b2048c7d98f8f0d96063e2ae8d4c8157055c06a815713ca19ac2e481b7045e10044ad897b131202ac03983bd0446086c1fc839104c2025446c84608157172411784eb0cd603f42e48157036e25ec37180ab165e18f419190ef0312063c280852312ed08be0ab857901aa172427989e501fa25ec4c48157036e0fa411b822f130601fc031806102463ecc7c78fad1f0e1b2c8cf45798ab61b7a117c5c909e619ac07e897b1312055c0db80ab165e02540c4822f25b643bc52e8cc0845f25b411788d91dda3afc49586cb17e1055e0ab84f98ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c4f4426f82de04cc137819704e609c440a48db87aa236a174c2c507ae0ba258ec38724d12c6e0228426960b01b40a645678ace059c0b48e868acf3f6c0b28ed083fb159c0fe8d34802300447de815f1cf52c0e3168056960305443974aed8006048256dc50b1a7d1a2e56d868a8d331a6438f88aa95b7154c8b64ad98b5a1e04371871f0e1e0b72317c62f22ad2b1e1c38dfc93230ed44c84abd876a4bb20f9c1f300ad2aee8c383fb0faa1d5c55d47598eb240ea55dc80d05fd159e2a88553199909163de93c102fe159c1224a87a5ca474a2f6c5ed051d27be1aa90f7109526e61f189ee83d30f342da92e103d1252e2e080c7129507ce1f181f706d207cc98e491f8b461492381cd99244915ee543843c8387070c42d432584560af41de877508021f0434987030f0625642bd89b924de0c9448f484fa51206f2051c59f0ce2028c6b192ab25a9120e6da8d5d0c1e0f042d3877507be0abc11587530506054c01581b1109e120a3c4c3cb0d3218243c44aad87961a6447b4a879b3618ba4bac22b07c625d2317c62f14fb451414745698b3e15a2481c3b312050d8e1e183628c0733c43cb8cee83ab180c0ea4a35826e04d456d4a2d945a297c0888a84945b04340878c1a93bb199c49c494d813a2d0a425c355074e0fb218cc3a907a60c62190c0910642212a42cc09113ba3d9a425c84b0a9e15544a68859012e3482425c0910a9e212a508caaf0f222ad24f6cd150f22346a4c4c137026a2b62190c9ed064123ce1df8402864323cc7b3921513120f8419049ed812227762a787fc91e702442a788f2939b0e241fc49998a9e19aa4c9c10f185d262604889558b9221a62a78820906b0d849b34717854e2d52382c35f21a916be1ba8480899708c45084409879a21a42c9823309550d8e0ec89a086a326142fc828886430f0496842f597ca063e5eb809717c5046639a8ae0819f04dc09a8ae08123033c048818f081204643ca8d03079a22b441a41198122033c64440f98e860f8c0ba83c506c616bc1658e4313ba05245d6805702820d4407c8119003e0c1c11882f4831f4854067c0cf0642063c0488cff0f224c1468143218ca2033e4e68091933217240678091064220443ba80490b8e063c1f381770996485466392db0b6a0f3438987170e12382c516861f112628fc16b44cb812225b4190c18f06424c1419080910b92063c06784ef035a01242dc80a10d4a0f9c05c8f530ce219d41598a3f06e208d46368f43069630ea190c0910b92033c2778049064206b405c827b13b6058c6b187cd10a61c1433384cb1a2a1e5c68c4705a5e23d4c2d6867113c50c864c480a1035a1a942e484ef01723d4c33886750aba352a048c091031e033c190870512aa18e631c81c48e0b485496d867f079a1c144bb495581224852382c4ab1326164c0a387e8864302442ad85c905ee27b42e482f70f2a0c822c8cb570f2a2e5a048c0cf031e0adc1f385910e0a024412a89768e0b06b4328897f1ac61f344298a348b23033c0c782b7035a01242c88b77149a058c2aa8b7f01222e5c8a893b712aa1c143e687cb168e2d04429880f1c121df417f4a3f828e00724f9c66113e611f2048c7750b8e05dc2d6809125e219fc4be495586ce0a04246c3870919033e2e481bb019e063c4aa8ad5260a258a4aac18f07be033c2e4895522f24b4238dc3bb06d6371a067c5c9019e06ea35aca790f2a2ad22c9c2b50d6a1c6a29cc59316ad033e067818f26060efc7b340cf8a72063c1ef80490b9201ac1e082b31b8e0dac53a81b725b6331c7059291019e1c3c5d68e2b109f45cc8f64539831e213c1ef85391ecd213e2e4884f036e4b6c663867f12ee18f4067484f831e0adc2dd804922a23d9c1868983230e1f544278a358aba35448818156944b45e41404a1b957619d458e4a1396ea19b45b84a1187c646924f9c233051927be0fb89e59efa21a20dcc619037127761b190d092db27743cd879d1a9922ce68c879b191d092e53c879b1565063e12588b312da025c0c788d8937f0f04201496d831e25b44d3cbfb0f222fd24b6c18f116624be2ad864f178122ce0c788b291c32fe43cb8bf484072fe43c68bfa83cf19c4556418f831e079c1258203012e20d2101c9cd031f092c0f382030092063c4b688e1012e24bc12581e7040601240c7809712da4dcc4d389e292db025c0248406831f09ec0c788e113b61c460d68ad4831f269c0c7427b97221e5c5ca420383ce092c2e4827b11c21c4404b8203125f06b43df47118496079c13d88e10e2206b44aa47118496079c388855d15651c4613d829b04520f042e4817d0bae199c97885ad12d225da13dc0490aba2e5404b840683cf092c13d8d03137e1e34680899903ce2bf438881ad15211c4613d804916da0c5c67141e780922db414d81950b76063444c809502d201cc06a82bf06e2079a13dc0490496172413d88cb0e22258c49789e512da1b040d68aae93cb08a44d385d712cf19d46a7492f972e1b045c8471191c216e65cb8791172109ee125827b0b7224bc4b38711035a2c92388c24b0e2206b45834967849609ec2dc892f156a1c4454a492f8092259c55f45b9809205f40b189e50f9a1fe42dc8317125e346a2dcc24b04f601242dc89e18c9e4eb22dcc04922a2256c14d82290b7206b44bf45b9876a264433a855d1aa1) (ReplayFast.packedGroup 6 0x12366a68d2d0abe12ac3218cd6873302bc048806b07820c842d887850dee4c943e5880f05660bfc92589ce815f024403583210782238405789db0e22024403583210a2209ec14d89c50aba024405540af81221e1c28885d6812302444f380af24290d2615a8ad9056f194c2754181a2d647cc62340af92d20246057864f012227e20abc3670502123451240af92ee02462e4809109960bda048c09102ae0efc98180ae8123055c2e4809105ee0c842a786170ab60e6415a81808123153c30b80910ca225fa048c651012106060c0870b16a1024604893250f96203c0ab82b707be2b2c0c08b510dee0bfc4c181f706ca072216dccb31976440c66e41579332055a125c3491245055e16d89e702ae092c265c64f0ab60e6216dc1572429092e0ab824b102a2ed2125c1570b920bdc4f381570a72092c18b88b282af055c1904203919a2a8a0abd3cf1332055c497820282af055c1df93cf057e100c16d89e102ae0efc9e782bf08060b6c1b881ad0536193c26580d51336048c7c4834b15c2312403c889885b706b48a8895b13060a6c0b783db1b56030416287d505b636fc6a181331bdd055e33581570c9e156c540466b8a9e19ac0ab892f264a1f343dd864f275a0a6c04e84dd13a5278e9d7923893a70c5c3278cba82af4f3c4bf82030a9e19ac8a8831702ad27166d580c107b62a1a4d6c1351ed525f6061897581e64a7c0cc4185a1b206124b6cfb50a5e3eb24b0c05f02990c3615c830c92a70c340db494d85624472491c3a71b6d19ce3398c6e921f156c2aa8c83121e32523c8cc3d0f2231022e5c8fd0b9524266558735188d20464088c1091fb04340888a7291b3208460848cd95661cd45384821904225b2027c5c1009d11869d384608d174d0c34548bd85522422434ccc1197921664b6939e8cf70f5433d480787822562192d3cf06491f6e0bc89748de705dc47e4105820a1bca194c3e306511efe4668124839b0eac0e641d582f225f2015c777005500be01781d48f370d3416287db22d516ce2d984408f2b0e2495846b58d6a2b3a3c6c0c319c51a0e3378d0289570f3496d8685095519ee1ed8bb4833f0b141a6819e8c8b4ab48dd8abc8c7747a489a4631a04614c486646039c1645822e6c2690cc915e62bc8b6c8b23258451c8ab889cb019467244cb8b763592180c17b099509ae180826a84a7027c4a6404984a60b6402485c90e3606ea25fc4ff13a50e66641879519b9094e190839904a60b6402484bf035a0ad441044bf8b9206f41cc82d9056601221ccc32104a64fbc16c80490ca20e62244c2dd0522164c134439987ce08d44ef4313845626b43418398858f0a3c145862504d1095e0ef934484a70c8416c804904a61724983871b05ed0606272863b0302191433d425385b2012438d85c9058e2c9c190418d944e15120c3c2312409047e27d811e8093153c0c38049097e25a430b4187830e063423f8858831b012430b818d0b22180a0c6c86527de347a024c0490c61055e4038d18809312fc12b81870626095c0c3848901224f3c02485c904a617348a88157062e063445e897e891325dc32789f8862701242e481b7091201ac18985b913da0b3c4f14489812217240db93ef091225da35acb070d562c7a318c1870c6217240db83130f7d18c625f818715aa061c04893cf12b5095e5ce8257097e061c35a86310a9e2f9a318c631159e0eec2018049166a2e9419687d50f7a373c52c831311b11ad635a82568c6316444d344bf830e12fa12bc25711c20c849e7820284af095c491863084af0c8498389f10f362d0a0c3c187173a095c0c3832111c24fbc4d34257830e095c5ce8321279e080c9e785c910d21e3446c4257830e095c5da429d853a254a4aac5e91f391bce37982d68d83027c04e8b38830f1b040c389c30d82061c12b898112d2304245bc6f914c11b060c385c9116e2554360851106411b0661e86c1188122de12b8187182222dc4aa4969a79e0c824aac257030e30440d68c2516820c5c535482193be16c45a34187830e20841dd832112aa16c48fe893b035a276a4aac3e10b9206b455a897f0d8208d415f8aae90430c844aa83c70b6247f45a3882092ab095c0c38a7912aa172417b831326c5235e39a8c5291971aac647482191ae0c823c6c5c702ee27143bc84771135101e39a8c74830f1e341908317030e0f1c28893ef23fa09ea0c3c3170b92232c2a7855b0cd620845b08187080d232e2e482f724f645423c6c2570f1a0c8235fc6bf04b246223c6c78d078e16c4288878723fa24ec2ebc66704f6232c2eb478d82fa17244f68c8f1a360eec3c689691a31137603c84dd01ed2d3e3ce8c3c968f24ec4ef4b438f2a2fda59fcb830e6a2d1a596ccf30e6a313a593c3c711ad02ae0558d1893d3346c3558d4e938b171c4e284fb030e263c0a2915b0a8520563cd8bf88d731e6c61f4257902a095c1f486b912da279e9fd832091af47f44b6481584ae235a2ebc2290bad20463ca8c4084af1e7412b42718e3a047481e425784e21e541f485c904ae20442c88c3c84af0fa42e4832104ae0c442e488fb10d109c63ca8271187a279c2c8c93b0b620c82138c2710d6a16445cd46b586424fbc5fd427184e231042c8c32107d2172412b427186420a7c1e9854f27de0fa4089866b0b2231d41d4834f07da20ac3de93150d6a)) (q (ReplayFast.packedGroup 6 0x2e445ca878b172d270e2ae8b7c8b93243c0d685c892cf03dc86b817e9287136c60e47af857e137437cc2b30df206c456746f992860acc37c8bfa890b190424246f98566259c37c82970f5e06cc52c47af9aba199c1da809d17aa4b0c18ac31506f61eba4a1c94312cf0ae41598b3492233c640b38f44921b2434488494383621be415982970366048c5ea8a5909aa43ca488c09d149d1be615982bf17e91a16488816902ce39da341c6f90d0919be0b1809d152115e62bc866f0ce21a0a337c96719fd0e76521866f151d0e2e4a18ab90cde2bea131ca1b15f1079e52481e7151500e61598039073a0acc0bd817916b6007c0118667071605d49d782630432270a4e2c135026e2b7a4e1c38b229d05760ae8d96934f0e6c30c83048c7318e40ac855f0e0e194c26e46398c7213723dac34b058a1bfc3da48e3877a0af48fd4185813e167c26d818491330a8444c459591c60d6c1ac859491c7238c1aa800111b1269676c8eeb08923b8a4cdc7691f0126661c3935483fb11bc01d8428809301240fe498380922c3a28ec0490a3915be024856e930301246a2497f809233da3cfc0490f3d1586024856092f701245d14977809229b24b8c049180125a60248c4c92c70124621495b80923192497c04918d1248e0248c54923b0124693491780922b72487c0491629238e0248c9c91c3012459e48d9809230d2466c04916891ace0248b888d1f01245b7466b80922da2330c049170d17e60248aa88baf012454445c980922a92255c04918a10d460248bea861b0124687425b80922c5a0f7c049194106e60248cfa82b301246a3413d80922fba07fc3b50fd9026e537878b18dd00fe0fb9313055a00fc0a4809b03de227c32a83c9077a0e349e4822b21f20a24330815901960b2409e8b1d0372049407f81a923fe06f20acc03f26260ab40a4889f07920ef40da409b855a00fc989814904b6295444f83870c4a195c144809b00ca0da42fc815884b74c4c01f82ad029207be0ed924704c906e6316926b11c61d220acc1f723920f8c255917482934c4c36983e3055a00fc9e4822b2626052416e87a3077a245c3bc82d3134a0a240ac80cb03690566156803f04ca076c989814905ba0b4c14481f70432472409e90fe82931a3c8e0403f855a0a24043803f02ea0f240a488cd11ee06e20a4c03f03de0d441b482ad051246c4032805d0292195430b84ed23c600440ac86d10aa2335a0f7c03f061a0df201fc1ef03ee00fc12d82ad0512383411283bd06d20df633581f38bae17220f7c64726261acc1f18917007e0f0c1de8289010e07cc8db84bb008200f436b8653252a07bc53c8c1106fa320a0f7c1ef156a16e63c78ab283df16e408681ef1167336c3c78cdc807f0a2404382ad045622cc4668263007e02d2466c6670d1e008c0dc48b3855a4c4c144822b1b8649bc923856c913f08ac999910890b3151492985468d6f4ca435b426985ba09a414847798eee1de402b47c987561f249bd45e58b4e1792410c3852489110e0318442902b01246a38c69069a30e2408c78f15e11f860248d488f3b012458c471780922e2a37cc71715a21be456b47178df6298a2ddc5bb0e2e328a3cbceb920e203a479a479181c63e22041c04901051e1e1878a7c8e2301245c2470ba51a0c62383c04919a11b7e51580e501da399a35cc3c913ae257c130468592e22c82339c5b5010b012404245b98b723102335cd5119561e4c6a6419f8186067a2ebc78f0f16329a2e4ccad0f32353a2ddc2a905462e32042d2bd010916e63c78c3e8b63012461c4001809200022cac049000230322aecce70cde19b45b2455b8f1e34c22aac793163d153e14d8b4a8a7301243834513853e0f4c70d8df489bb012404244d39a2a137c65d44cb80923442255c74323ed12368aa830e8403027c68041b984560f8c3d182dd056208ac1f187a3129a08040dc832304c50c868c28d1a862f25449c240af8d8e0c52048c2a905462de2035c6fd18b501262e4806b012201244ef8859015e4b745a78c10815f01ac02480910b9221644ef80af0f3a2d3c55788210fc216541d58cff0cce120404f87cd10a6382468a40af80d6012404888d906410126024832100d6024424680af27a20c5a246c6b9182102be048806b00922042048c049015e024404b806b062f15546174091812201ac4e140af812201ac3c8409192d201240358651130101ae057806b0f3a024419085c910b2277c2a7890f022502be048806b13be172442c80af079a22b42aa831687330d5428940af8b9206f4035c06b015e0c84196c64100110c5e0488d2c84f704340888a9e815f024405789990b7102be04884d3012202bc03581ad12c60efc98189a7053616ec44c807904f502be048832100d617245088595264a1f2c3e8880f113e25ec4b1817706e2285c2dc80af134e4c0c1c6854f062e185c2e38a3f0ce60b141a582ff14ca1bdc19682a7047e27dc0e78d4e865b226c3b68477131d0c5e035809114224c943e687bb0b92285c2dc809d09ba09ee32a86de815f024450885c900d6285c2dc831713d901ae048839913b61c44048839913b602bc03583c1064216c43c286f70a2209ec1d787870d0a0acc6e3924b068e273c162832d0aaa1f543ec880d0f760bb40848393012a024403583210a2209ec2468797054e24746988a1f19b5) (q (ReplayFast.packedGroup 6 0x6bc62481b315e60f646ec8c830fa60d3c414827109ed0eb638382a5150214d417982a515020c949878cdd0766332c3478c8306aa4ee41ea87d30f2620a466b851309ee2f041d681a719651a4e5468cb2864b0c94665468f854a2a041a1c1b30e0d0a961798ccb0d1e33743288cd7064a1c1c3d48c190762043404b92cf2356320c5b08667054a02740bf834306ad1a3e665871319061a4c60c870703621a3c57946938e0e441c3e387d303621a4c579471385e61e4c388c65119ad1c169628cd68dbb23046da46af83621c1a34dc1b115e51a4e4368cba8d1f04d42df871b178237d43ea87bd0d1e337443283248d1f1c6c5e083db06d6373c9ea8b6102120ae4473467fa4ee32ea29ac1af15e50bce1798cda89f3163c66b44f794a22d821d6c79307aa05bc23f83ad0ef61dbc30b85bf0f1e04d445c87dd19b619fc2898cd71782052465d8c4909ee13e467e8cc50a6a09c44ae8c188cff1e3c66d834f06aa312460c8a41064919ce2ba92628cd7170c412463f82c6297a222c42326ae111231cc163150a02745b2461594f6242a2ebd2db27ae3d740de458f8b1e1e4c66e458f857a0aa436183e913c21ea460c83a706aa236c089856f89da4bd22adcc7f169231e40518c768a1f1da42a34489854602741a48356888b1c4c7ae44258a1e00ba207c42725721092200c5c119750f860d78a8086930f4462443258a9a3312179c553199504ae43886150256145423b842685df0f9c24442d7800213742d885f9125e1b0c01085a10df6032215ec6c309b90a0e201802084d30eec38241cfa1ba44440e741e98ab634ba0d2cc3d151e352c37f8d28826f00843bd82f68057208414540218fc200840158137034a16d404281e884a73e240d08ffc83d307bc0e280010e2215bc49782c504a602541c9810903d1094e425882f0f7603bc0b281e9888a27ba0e2c0010b61069601081bc826f1f8401081bd0ce6020e0f782a30e2d00ae3f0802109ba213c3f08021037a00ac36e84dc805706ec26e802b037a044c0bb80bf0eea16d400081e90106039407080dd0b2607142ca85390e9a0dcc7a390ad1da600d48bd8253026e40540d293392691094e4b182a3119907a6000892f079a07a429c87170b6207bc4568cc707520b142b7891d0dee04444f741e98ca216543a6837320ed00ae0de84dd017e00ac2e38177000207a413482830006094c3288372850700040f4808309ba0a0c00685b50eea4b6c9fd867f1bc211f41c989f90b190a0e1e685b50eea137414188ad038a4fec2f3873f03aa049c2a480110c7e0e7a141c2bd09b909a60f4817709ba068c0a2813f04d2071c14182bd86e6094a141c3cd0eea22b46638127215e4ef41c9426983d20f343ba800504a60dcc0e28cc70bce298a129d38b04a500ae2e381770eea0f9c2c993a1027e06f400085b5079a00ac40f82690bde14042c691fd08f900ae1e685b50eea08c41d1802b05ad094e112803505e508b68c98b2e80431f8400084dd04a6008411684010bf108b63e0858f0f061bdc2d880c9a24a0bfa010c4dd04a610041e082bd01920d1c3e0858f27ee1e0c37b93cf05060c94349840f07d2245c4b4897112ee248c4bd83e1074a027c08683b11a7e1f343e582c30f76214c407815305de08b40e58265016a12ac01093891c1237443cf885f0fc9094e129840f0f3a06b42fc425389ba4f3c0be80b90782175c4b48971119a094c1d2859f021a0ec43e687cb0f76214c40784ab1c121a6c33387af12f64f5c06483490dee0d1c09282ef047e3c422ebc17d09ba4f3c2eb88e10cd60e940b1859f0f9a1f2c429880f05fe1bdc9eb86671c121a3a2ebc5b1076a13749e7817d0bae02e41e083e9058a0d2c086817f0f9a1f2c429880f05da1bdc9eb87850b1e16b40928f1307ee3c4414d879f114621ec0dc86671c121abc8178f1a881f1f840ca8639036d091e1ec816f103a089c5234245912a1fdc1db877f081e091a0b6c16d074e02741224285872e0a121c3c26d0f5e0f8c1b28a05070e0fe2502ca0506ca2b1251ac2b1226d122e23a84cf091528965128a3518952a96592878b164517c655886fd153917862f085f092ab25548f84a8f8df61bf469549e587c62792545c3bf1b8d175e050809d0bad19be11b866e94f708dc0b1809d14f52a2678f815f1ca52a1e543816502b63932543cf0d02be392a464ca7d1191296e30e921c91fb336c2ac8cc48037006c7de81611f99172e2e588fd14b529f62f5804521c9284661e810d1421277e4ef89e119010c161b5830494e722cc6414a6f8f1e336a536c2a9053e2fd2393c63d0e4d2996532900f02be3b2a532c16102d23a4a4bcc78510b600ac4bc410198ce04049604a63a15e4092433c76f0fc11a5e34b886694c30d848eb4a4f87fe2a4a524cd330f922ad2521d01102be3b32465c8cb194d1bd637a90a69473169c3c44a27826a3262512ca3502662bd241fc615107d287e5e386ab19c5286e1ff8c789197232c5da4a178a4e053c65a868486af0eac1ab4a11987a044454c49f989f6140c09349f7911e36d438784fb0b86169c97887750b1a125c30f874718ce10e4276433f86ca0cfa12ec5a704b927c638e90e493db1aac62949e7921232624f0c79919b5277e3cc8c8293b71e2c68d49d78f322fe218ec31d23e500a63d4802893a70f441a78ddc939f) (ReplayFast.packedGroup 6 0x73620680fe83931aac3d74149811e24ca07fc14901fe320a0b6c147185223ac41187708277170c27d888f110e297207fc70703621c1c0e480ff02764b1428882f304e104ee0e68a8102762bcc38381c91aba199c17f8b61076a027498889390ac6244c3fa40ff8e0e07240b6813b039a2a04152936d01fe0c6419242ff8e0e07240b6813b039a2a0417f82a501fe0c1c18cc51116ba437459b42ff839205b40e68a8105fe0c1c0868c18860f04ec38381cd15024db407f8bb709062d6217fc1c904e21c1c6ae86670eea170c447849711361be401141c9839205b460c41c9839a2a0409d910719b905b60b6813b039a2a040e48cc5021e271c9b68b610a2232ca0e4c16d039a2a0409d8cdd173e33120b6c3bb03920b2c1af88d502da1c7416dc217060d05b666d81c910ca0eec201816c83930734540813b039204249a5886519b90726138870721ca1c8438e8cdb0b4613ec29190e50b860b6c907863303924b0216dc5a309f6148c2e187b1039347742078a8d02d904ee383813b0b4e072449d886511f90b0e150851e82770b0c66d816d05fe1abc09d87cd10a61f1c3e9870704e22bcc60c888f09ce0c6465d82db189246145b083fd17810bfe66282c30ab2336a161c2c30a5a09c2176c2b903b24e92161c2c30d361c1a161c7c70fa6185c161831918910b0e3a181c911aa083c20241c9983204ee1388707027631243e387d303620c64579413b8e0e170c09d82d905da0d9c3a1876d0c1207242d2831d0b0a162427d832d268107261b383dd05b20734540810d03920d9c3a181cd041e084c92583bd0c2a02e4161812505fe3c4a161d14518cd07263a1876d0c12072416182f389da223a161c1cd02920b0c39642ed99b61c1c0d88af3197604ec0e68a8107621f2c40787c70fa61c1c66b878b021a0d647098cdd06f21b7209dc1cd15020ec43e5880f0e0e04ec179831b04e2170c0d884fb151a043418e8cdb0df60d6465982ed06f219fc579431d8e8627ea18dc65111f90bfe0b48e4a85e704ec4df8cdc827719441798c49058a073454083b105b21f2c407870719b60d34247813b054a1b74661413b99b60bcc62487070f96203c3e38813039a2a0409d82ff0aa61bdc6da8cc90bd6182c464413ba79e139c0d8888f15e204ec66442f385e6312438387c70fa606c418d8caf22d62ba218dc8d104e10bce0e68a8118921f2c40782ff0efa1c1c3e688530f8e1f4c0d882f3063310048c342f3839a2a04575829d813e337a0f1d26f220105b60b68cd6839b0d0c0a48c82833713ec823416d8f1633720a4c19b0d86052438383e9055209c45e085c307a6277c3c98cdd0fde1ea460c8cbb09da03142888b61053a0bcc400816d1501066e0cd871102921c1c5e08cd707a60a7c0e68a8111664b145b09307013a0d5c60c41cd8336335c38893fb1165066e0cd81cd15021c1c1d6871119b61c1c0e68a8103360d6c0d78ae910220524560829f0e0e4b1496d8ab70cce0ea411480a107060c620cdc711039a2a0466d835b02922f046598a6f19ba066c5b083a901420c6441787f913ba4b6a0e6c71119b6052465981e3039a1c448fc87cd0f76027c66d829f27121e3c65c41e38e0e1c148fc87cd0f76027c0a48bc1274e4e2465d41cd8f1e2efa0a4c31b196607341ea814903c6132465d82a301424ada0f1c1e319ba09c4383831b1966223c6628597039a06540a483e9036a028496d8667063a32ea18dc1e319ba07340ca831b124a335a18dccbb02920a8c0f18cdd039a0f5438392c313c202743d48a8105e630620f1c1e30f26335a0f1c2710e0e170c0e68149151a32ec659859d0cea028418e41cd8e0e2bcc1f081cd19ba09c457981490f1e336c0f1834f147e31220f1cdcf0f7a20ac3e687f905461c1c13885c3046e13dc3c9837b19ae0c6c34941cd8e0e2bcc0a482a30b4e06bc54081e319ae194466d835b039a30641e3885b0cce0d249838cb286932f241bd8990839b0274151827107521c1c0868357039a05fc1a48cc50f9a30a444787bb0b15078e0a4870715e606bc540827113c21ea460c8a3f091105260a48af316c2078c66b87930b1e144466e41e38e0e0fa45b092c50ca229ca0cdc7070a224b1427c414986fe2d8454087070b8a0fa4138819b14e633742d0879319ae2a3465d8cb323f2027c3e687cb10a6203c70486670efa078c60c82ff0292312445a8cc483c736cc72181e282933374405814883371c1c96283cb0a22335c96489e10e2a066a0a4c14918910eb60d78aee874b10840e3437f835e1c1a173c52b0ed90b0e0cd8cc51502194416182e706fe31fc63b8ae314362e9a1bfc59b0ca235746da86670dee032462482df052e335c5798bc10a3e32ca173c7a918310b0e161848319050b0e54093050ca2156a0cdc44515021ea432881b105ce04940cd8c7f180e31ec63b83b10b2e0e9404f87cd0ff20eb45d382c301722d2478a82a70f66250c1bf816915b50b0e0d887a9180e4b2c2f286f30dee0b0c064854d1a7e312463e8347028e28a21d6c65103621ea460383a50f9a1eec04f859718fe191429b8b49017e4b2c37b80c90a9a31246148c7c83371c443d48a81198a09c46598c190b2e22f4154819b017e30a41a443259826437465842f3835e2bcc2158cba854b06cc17342718e0e332c17982a515020c941d68c191482)))) (q (q (ReplayFast.packedGroup 6 0x15474f862301f6014406d8f79034235dc89f852d06221a12044c0551d3e016481980ff05f237e40368465088205940b48fc5206200f40748f26807b03ec01e849d003e0224178863f2451016602a8e9f00b2015474f846b088203a407186df1e4d016622992872069015629f846f0a7e11a429f86af206a01543748213206221fc8144055a0660154357853f0d1e3c9c36990350dba0164422886308b214242868fc523ea1ba4360405980aa1abc220853f00b210c47f984bd0dbf49f47bc46dd8da640d4311821320511b4e234853e8d831b04818468f8a7e11a43478f790a7e015435790350dd2084c818902900b6188c21a88490fe6481c6b08819062209b443e8ff28d1f1abc220809523c9015629f805508d240d202ac6af0a5a1a3c02a46af88e214fa342d18d086916ae29785310d0a40ea29fc2230aa21a4c81a844f0882112c819803b005a07f465a85ab20621abc81d849505f237e4247889b0a7e1b060b08ff28d5f1cc4297848f2326152234dc5c311351a4e314924e8d1f14c48788ff28d1719cc9f2468586663fca340c18903c519fe0d880d48cdf013418f888a8c8b06246ff463f86560bc231bc7991911186639a8d4c84ef186431b827704e63fea31bcf6904ea3dca30ccff9200e09f47b546158d0214c437a45ed906e210421a45c986e20d9463845af89c646222d6c6eb1605163e2af84c71925162e04f80c3099e03c43db87b90fa61ef42c4c5af1c2515862b0844f089642fa2b0d0b708aa432a095c5c302564b02223d0510896413a209c447082511662238560886b111c21a4431888e10c207fc45901fd135e26b80fe89a3134407f455f8abe03fa26fc4df01fd115e22b80fe88b7116c07f45518aa203fa229c45301fd114622880fe889f113c07f444d889a03fa225c44b01fd112622480fe8ad717044be4399874e0e6217dc63d05f510060b1840086ff1d541bf42ed86d60bb2080c5c302010c161dd83048ac74c3c47743258b5a0c92029c05314b5156e36992468aaf0e344d341fd8c1607f212ec25d00010f5e3d4800084df0f5c1374409856a1022005c779001514de680878f1a0514d668c878f1a3514ae3058b1a8a3f003c5764513895a1cba27cc113012e185a095c5a30b861ec427d90e50c66148c8ab80030255115622a80fe854b0a9452144f7a3ce13ec50644c78aae03fa259c3d9026612cc2b18aba896703243ab888c8963216c48d8780891f044c978861689131cec4cb44798a6214bc8054445a00214cc845442f84560ef41ef83a285f707ec320862505f60df2215c5a504ca424c259407980f203fa210c4c701fd0e2e24c889a84c70e2c131406f921a058c59440178c6e01bc00b440d8dbe28ac3c88eb8822b04543cb44039416100c08ac11526bd100e20180ed01ce38d2201c1671d0603ac72544018cde2db21fec6c10c7d0f86151938e87a739ec74180e51cbd0f1e7b0815b1ed90eb601d8270870f003c001838382420cb619681610d090dfe4eb8bb4860f0c1c53c434d821e324a1a1c0ab17f10cb6342815b02be39f2192c70f1c090c760af8a1920310a960b482a486330c640ad81651d290c6e35a81350db10c667e0815f1d050c4e3cc8a2715cd0c1e0878c9485e71e6455942ef84f629aa152c1611d290a0e0b08e9884e343bc41f842684a718648b18fb9045b125444d417f885e03fa0a8c3e3051a0a3c1189235050904de3618282809308dc0be810d01fe06f41d8817f0abe1f3442987bb0ca201244bf86ef05360d4409b9103061904de361802113020d944034049a79e05f403c8137013a157c4c081b700920d4414d9351018a0c32024c3df057e01240fb8365070e0a2c1c48dc6826f157c330411b821a043c59d40cd823641da059d31f01663cac11f8f50816708f41209048809302cc066844722b61b0c09b86c30042000422388690b560124223877b035a054443441df92b60d2c46c415189f6171c4758543100a202208dcf4701d642b208ac0ed01ce3d0a059c11b016606c4024c447009102ce08d844707ce05dc15a81150b2a0d4c18980b2822b046c22382b507ce05dc08a837306260004059c5c509ce06bc0d58e1702a202cc11641158236111c15a857b07ce06a42e284e7035636b408a41a98d8604da08dc2b5023606bc0d693fb05ed046e1f385c7274204b417984e70b4a06c41528593028a111c317813f02ee094c1a98313060e2cbc32382ef0ef214042c6922708f2022c138801f134a046c0ef8a97241e06a41f580e508823bc411f875b16a90c1e1f393a1025a0bcc0d88145088e18bc15284e704a60d4c918807f03be12c46ca4253888e045491c825305ff28cc07280eb1e01094e8388f3501be094a08ac6df02290bce3618195004200040de82d70b92256c46c807905930d2c3e142a587ce4e8409686c3032a0d1c1528373036206b401082d70b92236403c87c2854b171c546800084e309c407080ed0ad63e92138d3bb01c6115c7c541a99d7a3afc2248eba823739ac73684491cd104568388eb908a241ba065c2b5037a1dec3618021022a051c0fb80ca822b06f41c986510ef61b0c010868b023604541648408819709c406580cd0ef61b0c01083e50ca205dc00085b527f60e4c4f981a90262331c8c7881f0e5509c63bd86c300420f940d581bd0ae60f340fb85ed13c9) (ReplayFast.packedGroup 6 0x418a0e6c60d08fe13b4220860b0c0e18242ee863f1eba121c23f84ed039a198430c80b90cc608fc334cebf089a420a331c5a908fe13b450989c30bd6123c0bf80791dc1198618791571bc22cba31fd08d1dd618ac18780e11f6118c607f8e6e8c57431c2268eea8c3339642268f4e89a7191c32684d109a5143628d850d0c320c6476b92870c3b112c7704619889e115476a8e7f250e056c748439d9636145c2ee839d001a455a301c44d08ae43221d3c3a711b515562aa8b248c03113480f45ff90ca34c22f8cb230f322b9a063c0c721963bbc22690be8b8f42d42298eda8b5717c4534454b8a963b8c2258ed88a9703fc22990b28a7f11049e380331dad031e06390b708a23b72063c457018d01460288d388a7b42b47698451214d107e76890a908a242921cec5df083e11f20f3c1e7149a19c41ce453387560ea45264531953a0434287cc2d021e29a208dc11b149914360b280ff08b6146c7f0434d869a29da279c743136113ae08681c4897b0afc26e41df86b2077a253c2af07be08ac1de8a7e8947125428b449d88a6112c75d449b870a48ea22cc1b9099e132a0a8c36503ee054221ac1ad08630b5c0ac410382064d6a1f7c5c327890d4618680e5066f18c4299852f203d0c3618685330a5e3dba170c2e11fd50c367d785311ee90be630593aa85e349cc15ec6d7051d096e7d685311ee108b611680e1045a114c0738f0480571b54115802a845b074c06e81f19cd6112c73441d39caa112c72b41bf9de2113c774419181fe114c8ad8fa282bb0a9c1508b32829305642d886fb0fc104a610882191b51031e77384491ddd02ce05982a3053e2caa059cb4d05362ea2056c9b317620a8465140598b4613ec96081490b19014630c8c6e805f3ba42258ede804f009c9e6802700a200bc2af803d250e016400880c70c52455c00193871d76181401991451d564a1c7468ec1001e49cc0df80b302ba3b1c0568ec50ed60bf409492db0d4d05767558e650ed2446c36b8ec3051e09f41a88bdb09ce07345e240b3818e18a48ab8003270e3aec3028033228a3aac9438e8d1d8235a46b381bf0bbe1824762850b02ba02b40598ec6815b142c18f86210dce196c4428839110202b4334841482bb3b0475d8a551ca2121c1218b6516f628248f4850e818f18a48ab8003270e4a1c0e940b38c52455c001800d0166410c2518191016902ce24c847c80b3009c8a2928700a249cc017855f09f6016407f80b30ee221543d8815d25163ffc7c5904f2102148418f876b018d05763d882651e3a0574330876b23561acc0af900882bb00f4121815f200902ce2af8027005e014402c92870ed214f40e9860b251626d44cd852904ca2a34059815d0cc1074e07f815f1ffd01663149145250e49cc6b38d6900b21da429e80b303a607c461481ab241e1d2c1f785eb064a0bda0f8d2731ad2359c3149157001a45140f890430b4613aa0f8ce6522fa0a3c57b41d38ed213ec9ed889b0c121bac23b8727223502ce11689b480b33aac7468e650ee23b1c3d8831f018e1dac8d5936109ba0af4010825b0dae44345014051805e009c2af80550c1614a4028845b1ace02cc02c8041094e459c214842709f6126c2c690430b8e223c75592871d1a3b1c18f84dd057a1b8c94a8e65018e1dac8d593610042096c4f28a02818f0c34487895b018e27941a840b3a79a009a028c051004d016602a8059111e170c7bb851a80b3137459792950dc501469438936805f009c314855f007a00bc02a90ed00a1015602a845b08aa3aea02acebf01fe41ea028c30f165d00be30386290db6195c1b783710ed21dac01793cd01fe49cc028849f094a3e2c06d8f3680a303fc36d815f00a21cdc29590e509b901469438ffe805f18a4763802f0a5a14cc9d88e8c805f3b1437386db09ba18a430385290cce008c028849f092e3aec08991570d36142c439802f1cf5014676286e709ba18a4263802f1cf614ac8ab843d0bd621ca013c55f00a2009c229844b1d764a2c72880550db61cdc0aa849f00b2180c39c8bb91d8e14bc2798c67011333c404f8aa080b3114c2258ebb00a21cdc36d87691d8e14bc26e8c6709f10156013845300a2112c75d928b1ca2157c01e8ec104ca01643b4876b1d8e0154762405988a6112c75d928b1ca2090c30588dd1d86186c02c911b171a195c763862b0a5e3aac0e9805b0fbe1af4420934703e1016646e8ec30cc24a2c728860b09ce109c5b98a4b000a000c26081af01a23992013c051007a06fc75e80ff20f24a2c79c80590ed2189c39c88dd04224214059908703a641442ff86590fbe1874013866306221b943a5405981fe41e42af805902aa01140b28fd080b3422c07f907925163ce401e8265210a02cc5ca876b21120156373877d0bfe074c3f28883098e1c02028c0511d7e114c8414051889e116c75e403d807a1d6402a8e9f02d240c40af8ff300a21fec81c40518eba00f602a8e9f007a057c7f9403d80aa3a7c0b281691f8a40c402c80510079016602a8e9f011240d402c90330a5a14bc81d86270ed2495481c854b1076220c2d5814f0e9e1b9430082d9160206b419b4051811240d410890290c46015474f805100b240cc07f84351086211441c88630a96116481c850901d30bf4439403d80aa3a7c0449035042240a402c903301fe0be46fc803d1e4e)) (q (ReplayFast.packedGroup 6 0xedc3de82f7077e203400082b7279e08a40e281df260604f20efc5b103be05246c341c58ca601e428e8e030992237c06184ca83871a541de824904ce436c2fc41bd818204cc16281bd246621d20dec2c5069609ba094c5a70385032e1208e4e81070ab409440498196020c26e81ad0bf2194c0e28717013a0122065c083035a0d941de8a14810b027411b91688107113404284dd0b2a07bc0de8717010611e420a86670d2206e405083490e1617e409e840901960ad48ef81a10312004220ad38108f10bde2fc84150fd906f622684dd037a4a2417b447985ee113632884dc888f48e448341578d2e47a2042c4dd088e02140ab865310d1055e15f83e902ae12443278550888f02144df87e087331e4c63a4085800216c40f781bd123a194408882f727f616d41e680850f0a4b6c37b866701060e6442b87170372165c0508e090995111628c850681bf3cd483880df1f1110de23c8444883f12540228517270d105627585f8829b370c937814c87c30f842a742e39e4205847a241eb89be135c67f41cd81821a0a063d09b01fe3b3a033c66d19d1015684c80ff1d99013630684d300aa1104026860b0c0e1824323864d0c9617ec26e8f5d03d6083c1099145039a031c30c87e310ee1df417186cf047e352c33b8b8f0ebe196452a840d00ce107a171c66920f507ae02a804d09a6183430386090c8e193432585dd1eba41041be81eb13821ebc03c8eeb1dde3bb43be89e883d70df4110903f0366273c4f185b2839b110429f80c70d624264850844d1d99021e1c292b480ab0134306860b0c0e1824323864d0c9617ec02a8087039a07ac03c8eaf1d6a3ab475982e31d3907ae276847f09e2083c8a281eb0a8241e476a80e11f450736323864d09e2181c3048f5d00aa0134306860b0c9617741108213249e111c0e6905720be418436787630fd507362258414810f1774326830f00aa191c026860b0c0e1824325843709da13c42d280871eba13642a0822104260174827905720be07341f586cf0ec606c4651454188a63abc10786610939136684b90b720b642cc3b19297041e084c3be85c720f21b1c6a544378bba193418780550c8e13b423f804d0c1a182c30386090bf6112c0f58213082b4164816906720ca0b8e3be84d883d703fc171844b0a163a848948eca8157421c225907e80ab07ac323864d09e20134325904100aa02ac33f82b307870f7c4444087811e021c25a40ab8c9a192c32384f10c0e18241e140558c961934323904109e2181c3048f5d00aa07ac02685dd082a27041be87af056613c40d88f5d086e2bdc6a880ab1f6e1df47dd443789e206c40918fa0882b410427886070c123d740f5860b0bba0884927828f06fa06c40ae829b0ec62bda18ec4ad232500ce019841485c70b8c76e844b1dcd0b8e22980ff216d0a6e836844b20dd05767c5844b1f190156323864d009a183430386090c9601542788f5d03d60a5c112904106fa0a5c278903f03621c0c7d0828f02b907368d89159096905760ae8bf105362e3202ac1eb0c8e1934278864b017e01540e68af7036202b20e6c297009a181c323864b039a126c6e385ba80ab07ac02a82e3017e193402682970c8e13c430386091eba0c748e281cd0936371c3678b8f0f1e2d4a18ec273017e0a5c0f5860d0c0e0a3c3678b3117e640fc3c78bae85c702fc14b86470c9a13c4171843680ab177432681eb009a183414b8225249e191c276847f09e2182c30386090bf601543238437052e0c7221bc2a7046e23940d88418863b02fc32382e3a2260a3a0e8c49b1b8d015613980552186112c867405580aa42cc84d90451ac20b8c0e840558896142c82490a305c635c2026c5d500aa150421b82110446183430386090c8e1934943831d0099014e310866e809b177c2fd80ff1d4a3acc74b8ef50066142c20a88370d7a014c0268ef3133a3bda2eac6030446183430386090c8e192c31f84dd1eba1b3c2ea8ea727be18aa2eac6030d9e01542a08211044618242fd919b047e1f7c3f186bd10ee0c742ea86790bb205c43be8eb480ab015421b92730c06088c30386090c8e192c31f8e6f1ce613747ae86cf269a18aa31fc5410c9a03fa2a0c055086e49cc30182230c16181c30486470c961374330854101c23e9a2a0c0550c8e180c21b92730c96137430486070c16088c3308f5d01c218fc7d544378c8e137421b86030446182c30386090c8e192c7ae86610a8242dc31f90b28cc33d7476e8ed90c7f1b3c3be862b8eba352a2a0c64d08a510de32680ff0c06088c30686070c1217ec21b8ea11dce3b8c019919b0fce20f4285831d082910de326844a863b11fc32380550c9a13b206cc05b086d015630684d30446182c29f84410c06084430386090c8e19342fd831d01b215047758dd10a161f9c41e841500aa13722a0c0ff063b187485d8ed720ba374411f87df0d7a22fc85e92951f4a05c431084c72182150418e461d8c3a3b5c22990b08c3b03fc30e46198c5642ea301c21f044618343268026890f090c72843c39eba0df20e6c49b11ed036607f8eee80ab11fc108821f0446134c30686070c8e193432584ed0882073411b8a5501b21f7c35e8a3900aa180c24391c511ee00fc1de83c306e5180e2ee9157250e0034910831880ab182c02a4487890e3b8475892131dd9121e2268603117e) (q (ReplayFast.packedGroup 6 0xd41be4029805205640158373014a0d4c01a804300020ab41e481af05f6270408a86db01a5010e000802902b200ac1b980a5055a00d40d785a9065a053c2e182fb0ba6270436b87e9051d00ae00081bb0b8606e4052802902b20f240d785a90ba6010c3f482ad000200a40d783c902b200d405281b9037616a42e185d300864774015822b051e0a2c1ca81c11842195445841c1800205641e481af246e27e488481a9113d010e00085c304561224196923703820ab4130861322120a3c02185f3036507064d0832d008649cc0d9402b80020ac427481c10fd23664196802b0365070600084e905622344458828e837705641238112837302940dc8c21037606f632a865109d906ee61081bb0caa1dac293850c837730841e482ad045619540e041b98002056415683c9045606bc91b821904c100ae00085cf246e00ac2bd87e9104604c64fc8546822b48dc08a40d3a46e4422052c2ad0792029410d9384814b000409880d30052029401a8159079208ac0d7821b134202c491b8bc305160e3c92386d50ce6041c4af807b007d04c600083c9045606bc1478bc303ad04061a9861481a7000401480a50b52170c069803713f2151425b85d281a70ab400083c9265e06bc5e18c2100520294115828b071e0774031807b00020a3c458868a814b00041e4822b035e053c081935b055a170c07d9173265e0a3c145839509e900d60008029079206bc2d481750eea0c2408080d30372170c156803502064d6c02f858d01f64cbc8d8904b051d00d60008309037200d41cf81ba806b000401a807b014a4f7423184390261029600085c30eea16a405241bb914a4f920dcc00102b20dcc1a992c5035e044c15681b78e9a053c0db901520ee262415489c4836f053c4f38051019e0aa47fe40d38002034c014815902020dcc1a983c90eea06bc2d48175035a170c3c48985055a08940d981b718ce13ec3138432836f00042e183c9237e4cbc12f88ab127e26320d9c0010b86102419692c1024d06b6089814f0e9a1852069c00102024b147c0862901a600a40ac810106122614156846506e60d4c0988da5081904c600087750b52170c21d8131014b26a40ea80a4826300042e187750b5205d434c84fb064a0c0c2c6805708f604c2069c00102024b1431480d28203000408086290bc9040600085e50bce0c242d48879258a00a40ac81af0c4e192402c856f029d01662a4803f8aa2044a014c001045606bc1f1803f00b217940148d990c4a0a52014c00100b200fc2f292db0fb60f8c1e4822b00524cbc12c862505190166000803f0fb60f8c0ba822b02a60f243d185a92626261414482ad155a04044bc80010fb62614144931307924b143ba817504560f8c3d180591f860d0410c8625062d040600083c900ca35dc2b680a50be604020b9c55515cd00fe0b9817504560f8c1e487a3007e0ab405891090c821a220d4c0010b5205d424b922c82e7056401f81a706f905be4b5800080b300042e1805882b306cc0004149809a195a077c0ef093a41e2085c3b90ede0d2c16281c5220d03be24e80ff1d79012639e931c8043000c7fa4001809206dc0b980490f3a147426580c302de137436180210ef61dbc226810b000206a440a892f02b2052438b85b122d60b5c1d787d50fb212ac40689030f760bac6c3823b01dd012626e8651035206b4024843082e7137447981a88217042c26e81a9057e01244a940df85fe037a09ec4491d25042e26e8651035206ec0db84ab09ba0afc09e82b7021614b44c1814f0a721d34811900b01cb3a6c07280eb1eea2f0c791413d89ba1b0c01081a9000206ec2d883b3036e20543b782bf1842230c0d382490212072c09e8227125e0ba40b7879c821724bc26e86c3004206a400081bb0b620ecc0db84ab102a1dbc11b83e902b21bec3ce84cb08b206e40b78e03018645ac3cd81bd26fa167423a83fb0fba044408582ab0ae21ccc0b941bb886a06a60dd84dd089a01240d444d3954a2c7a25ec1b3097901a6034915881c7134c07080e31fa5134e7b180ed1ebd12ae0d984dd0ca601e2248d3a302950ade15b84ee826f0efc3bd81b3026e137223cc07911bd10569c187aa8813140c9f243b787964b2442d89510dd6265a1b3c17b02f2007a1a4c53719110c8622d844f08aa3b5217bc04d223504a642d81290d2e13b216dc36707761c7416582db11a909be44e877e848f19542a841ef87760a041ee820f09e5077e1de875307f20afc06b41c39bfe490a0cbc16316c6027454140fd81fa02fc4f58151857e1b5c0f740fd857e070c273865300f2077c264819701e21edc3e98267048e03f436b815084cf0f646f240fd857e03f4133868d03be194c03c81950992065c07887b70f721f4c3de826f0f560c845fd426f925629620cbc1c301fa099c0ef84e71282100207ec1df0ca6070c273807909920f6409981970faa1f643de87bb01e2157c137865101f909be96286511495099e0ef86530386139c03c824794e2313c2c58c5283df0a3c15f92b1071208444ac41df8366070a0e2c2470f8d070e0ca82bf12a6000415b93cf10ce380c15f816f0d86008428e81df0faa1ef40e281c3044e16c4481892e838b380c28e81df0faa071438b41df9c26461c25541c58d8600841db851d00020adc9e7886702de07143d085b1058a24ba0e2c6c30042) (ReplayFast.packedGroup 6 0x11247e840218a6a323a009c013005e01fa009c08900da004c14593cc8027022403686290006013400980210852137476f8e9b08aa056c0b08ef11d163b4c0d6887306de0522044c08922b600be10c8013043e009c01080a50abe131c2a880791b0a3ba46c1802f089e3bc40d6849f2516125477b848f04ca39741c0824101222dec1b88b4c8113456c03fc07f08a605a4853407f802601fc0838021014a15446c28d831da600bc0b3849f092a3a2c247889b126901fe29e8169037d004e01082210446084c0098089244601fa044c55f098e154402f806300ba15242268617022603343bd93cf0782371c0b082f501ae09da009c2130446088401080a50abe131c2a881ad244601fc02f805d0a92185c089848f0ef614441e08dc705ea25144a3801280ff01fc921803b09b2112c85381671fd10086044922304fa0084121427d8112008426e424381123b7c22a8ef1279a02249398e75098e18a4943828b1d36056c0b08e8b1da6086475484ed1162455c8a286db0dc23be43228eb71dee09941478e5d04fa090c59544dd81fe057c943901c80430084044c5510abe13742718453089e00bc778851b2516097c27c8e5d0ffa0222271cee902ca03fc7f4852b2171137665a822309b2112c853816102ce40849188fe889b3427c0b08167203a48c47f244cb829e229c1b944b789f64e72152c2a5089e2992250cf4f08963d2a0f4c55f098e07a42c7449d80b24f32241c0ef250e004222cc5670d96282a215c44b213902ee06980ba87fb1774325814885c31b3c365854b228e0b821f4c6cb05c10d763368c8885c30b8422585c684e3346412bc5531a15001e2688321000e1544089825700fe017c1d14257860600d41cf8321006e0d040dd821b0882088c04984c70262034c8b885f7028e095c0ff8bff069e3022010c02122b5001e1f48551013206ec13883210446086c110809308820d04098857501a6041450e803513fe017c91885f700fe0c2c0ff91990ac2001c35887e5103606c419c91dd07f20c441de835d07fa10aa1a0c1bb03722882138c0590a35026630b80d3078206c404c8271115e0d0425683188133185c0d883c106421c0c1108223042607449258093013205840a78f70889b185c3fe851113c508de05281310376154411b86910c2d0c86190861c85c3171c07f8ee485bb015c16e85cc83ff07fc170443399fe10cc681443b9faa112c7eb4435837604c2219c793191110c626a8cfe82f702940bd910488573d5c3b08f42881f0a7442688570fa61f442c4419b8376066a1fdc1bb07f508be0dd814905ee08ba204c4fb071d015602a845508b63b221fdc0a502610fbe31c8a4b0dfa0ff21e7c14905ee27220cdc1b90335024e1e7844f01250f3e84c844b214100062048000876f0edc0004129825200021d7d12d00010eb69ee800087471a2c000439fa7ca00021cdc5af00010e3e932800087031a6c000435387de000200bc017000104ae095800086830eb4000427184e2000219ac42b00010c964f880008647247c0004317a592000209dc13b00010c264768000860719cc00042ff94fa000217dc40f00010bae464800085d319ac00042d78702000216ac56300010ade97a8000856327dc00042ad8fde0002155c48300010a2e3d88000851320c400042878942000212fcc67000109262f58000847743940004237a7b20002113cdb5000107ee997800083f32a3400041dd9aba00020ebd2c5000107161e78000838344bc00041bb8b8600020dcc5a3000106de2e28000835f06bc00041b1836200020d6c4e70001069e27180008263174c00041158ba20002083c5cf000104162d4800081a7169c00040a58b4a0002049c455212d022e8988ff7051d01664478000808718a43c34035a7da0002015c28b0522444c4e84029a2ba48f2012c02903f20ab44c2802504161ae2012c001005207dc012802b006a194431a87770bde170c0d385a903a900d6000802b0b86009401481f903ee26141e481af006a4cbc4af85030a86194c8a240358002170c89f81308057009401483c90056082c4b9402b800200a401281af03ee053c0fc81590792257c01581f7029e07ec10493850646141416a9237020d00ae1088042804b00040d7802903ee00ac0a7802503f607e40ac803512be48dc9364043a46e0cb201ac0290792082c4d0402b8002009401481fb005617940fc82ad130a0f24115873b008600d402c91090c261a2434f4059930a00a40fc8043006a0f24045820b2709010e0fd82ad0e1a283c49340358002170c1e485a902ea163444989f912be4cba012c001005207ec0fc82ad03ee26140d78035004a00042e185a902ea3084507913f13f209342c64025805600d4012865509d900960128000806b00040d7802903ee053c01581f902b2195421f80588057000401481f9055a07dc4c28159079208ac0d7817506a60dcc02180350b0a161c1d182870126140c0154035800206bc0ac82ad005207dc0fd81f9079216a401a920f0f0a0df201ac00106e60d4c1e485a902ea00d40a7913f0b864cbc1be87750c2100d601a80008087000401481f702b20dcc1a981fb03f20ab41e4822b035e0e3c1cd8105066a010c50092990f7e1ec47fb81ac8087000415683c9035e4cbc4af82d50e9600d601585c30a8d00ae0db81128053056401580290ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x21c0d091930076057436d80891e72112c79b408990b6084c24d8551098e044c1a080b2810f021c08986db0ca2216c2eb83af0426088c56392610201021e01886510ca606dc1a085450a021b6c02684b080d3045401881b702ee06b432988b10db645749439273279a18a400681ab18520e441ca8069208611f42f786510e9501a612685470cca14043934045836200c602280fd006205640d686db0ca622c404182bf00f2010c13a80691fea36640a840839202124c05c4069a24e16440e940458062194c0419145008a021c03482b5051d021e0d68653249200348be4083808a15dc2c28083011209d432986db0dc203bc91b8551091e08b41cf808f2469011608a8653011a1b8436d81ad1162021c04180310aa2123c0dd839f006a21bc07d84e5008a052a046c08d0061021e01880870369023632991450dc20bc2043c6530db615443fe863d009a140416e40838dc200c404186d709ca021c0689173154e023449e4087810600c436b84e5025606b414786db041606d405b838507c6021c24881fa81071b5c0418275050e0cb40188211051d02de51a829126420e2405b81fa810709d414381b5065a04ac01886d70106084414c408384ea1b5c0d681b5065a04ac1c281fb0ea200c436d8082853306b4146894d07121d440fd4287856a00c2095c031056a09d4095832d1b3200c410882bc8257366401891dd0dc207dc15e40898ca600fc0d6865305320bec02081ad0ca60a6417d81b502ea07ec1438393071a022428d84fb047604ac12f91dd06a6472a14cc653035a14aa13ac653006206b445882ee82731544247403184ea04e401886530ca2157c213403182b200c213ac03102b204e457381230272194c03c84c901ea1eec417865105322c8c1ad878f14a22c940eb8abe8273194c0d680790062132407e867b024609d4230921701ea323c6718bd516ee1ee405083a90e321fdc49c81391a3509d607e867b0ca601e426481d704ea485c328802084eb00c409180fd0cf606b4329807901aa13241f085c11c261f643dd87ad01e202541e48275085a130c23a8bc7053e32221f0c9cb191d0f2632980310aa21ff213ac297020a06b432983c903f64a8c116844706821b6c97c88728063048c0da865300f200c406a84a104ea488c724427581fa128406a81ad04ea2b0c04f8a3684eb03f413a406f868225ba018c06f035a128465a803080df0354329807900de07c20aec1ad080101be32981ad13fe0354361822111621b6c109821b044609940ae806f1e163c2477e8efb1e0208fc1f5919f1e0901be0d6859102c601bc07e83e082bb194c0ae40318ca601e406a81f101aa194c0d680791c92458c73086db0dc200c47328265047e058c5b644a1a516194c0d689ff00f203546e1915d03e109d636b84a10ca606b403c827515fa027c51e42759c923c2c15d8eff04ea084c77e44a1835a164405c81b5057e245477f44999a6634b43c98c948913154430b447f8bd222ec244445ba50e122421e422f89f608ba22bcc8f16ae29e465380a3191109be2d0826e802f005c899806d068911561e885da88a32c942e08d1a889f45c4098444d8b4216745484351965e118c1a8843688930f5459144318cfa271c683442f94ae2b345e2858b17a1109e572829f15991096250844f08aa3d22191c3230be9108e0dd8858883f1d3431687490de20cea1cec4071a2a0e74203c4cf08610e7626d8ce2864713f43758322863f06dc0d542f5942209843c985ca85df08841098703051d09f626884d719c507fe0ff90aa81ff03fc80c86011d2903fe07f845108ae405a13dc12523460eec998427784f6264c17742618a1e0b64088853084871aac52c423d81aa00e41ef823d055e08ac35d8625009a1de421791731b3205648db8753043247b44719114847b0ef406a82af0456098410c8752827b2c140a782d1114103fe09e8e9081d71ff455140cd880e3542022c7450e4d00ce0198453008900ce02280330062116c8634045806600c4771844f1dd500c603c80331dc6152c01880eb0eaa1dac3b48ef51dee03343738fb9270e3a9402284251d0903ae019854b01d606b405280312516396c77182f7043e3bdc0668ec10a5e4e1c247800501ba0f3c91a8e6e81d700c4019854b2516396c8b18ff51d4a087c7608265047a2db406e81631cde06bc6cc40cd83723bdc12f852f091d00c676780330a9635ec01881671d0a041c025c41f0a5500ce9e68629061e4a1c025840b0c62033408a8033018e1b8407f8e5b01ba3b02063c14909da090425a40338096456c006928701fe3a5c019922102b63a12019c04b0c5203ac9e680cd022a03fc9438e97228a102c018847f035a12640a490431dee00cc10c80c680673acc18f862108163a9430282431dea196c2858885107200ca121c76b018f058406340cd88aa0332075c0ff1af5033607f8eea8097012c07580cd00624f348ad8003270e0e0424a805880974a1c80d815f009509060dd848908ee192c02b41bf83760e2c32240eb819a012c01880890c520c3c7d380eb08b642ea075c4ed0dc2038483e408991e206ec04482fb000a000c8ab89bb0bba108c28a82ea819b38f4305852880973b643058629019a012c21340cd814a182c6bd8031279a456c0dd800308520e0424a813081130e743d3407f81d6115478a402f9f9e) (ReplayFast.packedGroup 6 0xdc410c804d0ca2087c320877900f21e94013803d0ed2004c01d876b049214b4328836906de084411187690eaa000c0c480ef035e284473c8e891cfe1b9c22580531d024a1c73b403d837621ac025823b0a361cdc24a833500661b3c01e8b90804f087c10c802683130dc410f865106d20dbc3b5824904461da400181b501de308424184c701223242021c371007d000e10f822306e21b0c0dd800303123f1c1f4862908b6010c344841883131b3c01940ef837604940c58873031206bc8ad8410800706ec3b480ef250e456c2a3800309060dbc4fc41d387f20f0411a81db03a60454083803107fa06c4109864103d2288492787730e5a1db43a18db903621c0c0e881eb824601820f4c4430011076e1ca892083a704540838cbf00d200c41fe81b109da125424f858d03a61c0c10981fd0c82074427e805701ae4a020e9c031197e0454083804b09da127c0ee84950b1a04540838cbf065a122412984fb0a762464173401f80fa01ec00f41bf8f262ad20d9c0d7222a0f8c16341ad9cce059c72f41ab896e0e7a0c8c6230d09063e68a8799191d032e5c882a3194d02ae26f84d11a2502662a68d3080c30f1c0b381611eb500261108223042600fc0049041078600fc00480ab063a46740f584ed00c20262055c0092082088418e870305de018436c8617015614444a2406185ee038a004c03f0426088c110831d0c82032c03080090c2e1c0c18681d102450186065803f063a07ac276806081971d942a880ca82ff13fc1c741718be22c7a0afc15f19fe027c557415f82ba26f410082f282bb1e649bb40cb8226089c30b403d807a08fc243403d819600f20adc1a707f505367dc925904f5038e091830c81670a3c1f1828d072e08c487f88c480ab01540da406b854201ac37f86fb052e2f6c1538b7b004a038c059406b86ca0564059806b02b202cc14b82a705420532071c36501c60534035c6fd00d606c4585414d868e17246978b9317ee0b1486e83df04561f1c0d88a470d05038e37f878b18b22f6c1ef810b03622c22035c4b300d503762398320805f05340b880e301ba00bc1108655057215e401940e382e203740178cff02ba1a942ad82af03620e7411e8a1f02463eca06ec0dd01c50536017815e81c7038c0b8802f03d6057410d815913fe03fc35285b316d903fe1de894e81c700bc67f815d01ba07ac03c8ebf0da21b3c3658eeb0ab63bb206ec02f19fe19540ad407f81c60f4a017c653005d018e1b5807e805f05c4031802f03621c0a017c06302ba05c407f80590a360564017836b038601fe15f821b123100be0ac89ff057e049451680dd244601fc01740dd9e2e3d8c06e8fd280c705c40ae80ff02b20164031836b145a049403c827d1d05018e31e865102ba05c415f80ff00b2146c0ac81b100f205341878062829b2cbc3a080b907a6239c51640ff82ba05c40c782bf0362185c07f815913fe1c0c02e827d02fe3d3c7d680dd210503fe0b8815d036203fc0a68d991fe905360c7832081ff06c40c782bf165e0be40ac80b9029a250451280fe831f0afc21f8d9b253a05646e18b2e82e30d24328843282bb00c4219815d03622bf20aecd0302e205740188cff09921134548818f183e0644627878d18c622445b64191a20e1f1c3e9878d04cd063e0c785c119c5063e1b68a91031e0b6c46a8ced173e1f1c3e984b90f5d063e0ca8c4f07b224a409993d519da0424192871d142d05c6018815f82b633fa0aec03102b210ca0adcd010f16340a0a8c58b018617040af819882570d541d3410189aa485a07ec4db013e4e0c9b640d98c520522068cb95013a2aca063cb2d1a0102de091819103e102ce2d58729116e299a049caaf04862a52028c3430db21cd402889ed1749002e503800b0d49017602e85590aa6024c0dc8d06812700c421a8d0a80c706ec0989171020a016418183a3006a0c848c992310bee088c10d89ff23ba0c2c2b0842518c60fba030c337013101763288d1880ab06dc184403787ae0492007c00f006e0cb402e852b00a9017601d800f806e003c02e810700ba0cb403c80311ad635b40258ec908963b2c9e68629070209041e7405d893a0a92007c037065a003c49a8054801f00dc19684c7020e003c5328453089635ac6b6804b1d91003e018832d279a45741e7800f000637fc4ab8159093100de2a8855f006e07f41a084f91a7500de01b844b00ba056c911900e80bb00dc22584c70aa2157c911843b2486084c110805d20b20a6c7cc827300c2044c30b81d1031d018602e8f990682191406e8f40806f15448068e291c4e056c7ea80372486489403180611f2e024c84b9057006204541108623053605c43f8884701b21304276842b1f8e189424781bf018d023e0d8814e811b06c48ee92872326053c0dd815903f201e48ee80d513aa4e1c22c88e503e102261ee90e1050101a61c889cc808b0a0c768403b89da00c63298079006206bc3708031035a194c02285510226157c01d8069036e194431e80890172292c0e9851b1fea097c960808d05fd022631e86510062194c2a88113036e075c044928b03d2097c9608249011b051c9074089806206b432986db04ca4be48b181db043203bc0d981a1045900ee0d6865313fe00ec36d89aa80770114034803b0ca615440898341010f19440f4403b8ca606b44ff81150062)) (q (ReplayFast.packedGroup 6 0x400a057c1bb002e02bc1e086170aa6005c05783bf00a613545ca82a7025502be0428017036e06ec02380ad81d2004a042c01700a6030c26a812680a7011c26a86c30376005c0db808504da014c009811d0f5e005c361808507be038a042c1b701aa035c35a81230241014e0dd81b70109011e0dd81b7008e014c042c2471625014e02381bb00a6091c07540538186011c26a81bb00a602145c184f91122166c6904085848e011a029c047002e0ef409782b90376005c43687d90f5a030c39881b70502053c02986550841014e09a84d50d96400c0299273086d011e06c8047010a04bc43687d90f7606dc00b81bb01b2052402383bd010a04bc077814f10da1f643d687d50f7a04d426a85b7015a01e405780c70a22069c066900301ce1eaa063c017037603a406340af8186103c04f80af19e904be0dd85730c2e123c28880b38cce103c67940ad810a011c0a480d9018613540dd85b71132162c0788095015a185c2888cf2815b162c00b83bd037621b43ea87bd01de031c28880cd2696441c08480ad0166288c1ef8b9c815b005c1b58553187d021600b8047077a05240ac8017037603a4101404782920364061873109aa06ec00b85b70afe0214075886d026a1f643dd812f054e0b3c4ba8e470526025403984ab00f22a441018a59038202b41b281f7008e0892097c01702b22932042c1bb010a0a9c5ca8553170502160be814901b21cc426a81bb002e04ac0a180ad025e0d9408683590aa602145c1414389aa06ec0a1414981b2030c26a8017024f0acc0934143967e02740a1856b026a3182095c1bb1a760344095412f83762d04618809d025704d42b541278d86005c0db80d501ae0724090c1071f6503660dd81b701b22c4a08ec6c3002e06dc1e084d281df005c074c3dd01c70d94059c3f9002d02b600b83dd037606dc22e83bb06be101486a820507f1022e15388328097069c33e40178376044c00b817b0aa632aa00bc1bb0226154c0dd811301c64ee43e9882907aa0474074805d002e05ec0db80c301660d5461f82cb009603544c38ac4809704740bd801701c603a41ea81bb02264ee43e9882900ba030c0598355187e0b2c3ec87bb0faa1ef42c1804b172a0a8c1498d01260e35446e785b9078a03bc5fc808b07c602b42c98bad0c8e16b40f0809881df1ef402e93071aa2373c2dc83c50546030c0188229024203bc3338a450ca6085c9e140ef878a0a8c3fb8e21048a02542cc80ee824300c47c7865309a1012e02e80310576075c99b8a611aa22fe4084934b053e2acc7c788d3009502ce0db8a5101662e5406a8bf905760a7c7c4411d81d2017401880e30376044c09a801702f606dc0a7874d023a4ee42a987d318e620a4061834f0d5a3db40da9011172a133c4d18d00823b32ac6238909120903be7078d3081d3038c0bd81bb0226154c2a68cab1a9a1e4c1548d51025617fc61f40e382f606ec08981b701b3154c59140b387c606ec0db8031056a022c0fb80ad083e261c2068653063902b60fb82b507c606ec0db92fd067a261c454408b837606dc15a930b127a261c1424017836e005c0da4071824a0bf412e401781de05ec329837d043e022c663810700e2005c0dd8113036e15fc1d08e19095e0e4c17e8767237e049c8b983508117331c329810700e2005c0dd86e9025e488c3219317011601b407480ad0d3a106400840ad873a0c62053c553022501c60bd92db0ca60df200bc223020e005a010c03108ca036200bc01702f606ec08981b70ae615f40388da501ba029c19b81b5015a0dcc08e85250e4200840778417009502b60dd80711b4a044c00b80a7066e037430581b701aa05ec0568211073a05bc10f8149208202ca056c3e30b06160415a8211163a0d141cb8328814f06ec0388da501ba06dc6cc917301aa038c0dd817b0c4e1d242f7874d06624984191860b1f86446c10f92f7082e0d84351812111560df2038c01702f606ec08981b70ae615f4038874d0bc24984198852101c63e047e1911b043e0a3c20b839d0246096a038c01702f606ec0db80ad09960dcc10880a700e2038e32980ee80e305ec7c08070814f05ec2b9857d0a4223a429140718376044c0db8337036a01c41ce80a71c1d02b60dd811302f6005c07185730afa062406c86291f0244cc290852305fa147c10f89b9118e0e7449b85530159062619b80dd073a105c2a840e3837606dc31e821f0ca626e421e80e2802f041c0dd81b7095a261c0a7832b064e0ccc00b8189065e05ec06e8ff50c1606ec08981b7043e194c1ce81b312da0a3c0c988e506fe2bda0c4c1b70376053c19583270666062400bc1bb0c52005a0c4c16f01dd05ee32a80ef837600fa076c031055901fe33383791182175a009c01300fe23d4589407f819e004e07282bf029e1d341fb8159202a1d8c07780ed0026408c03f8d4c81df0fdc80a876307e20afc15781df0686409a009c1a7002503b605c8a4b1e4501fe36686c900fd03963a6814f01de408c80580ed01c903be0a7874d0026402c0d384711d36056407080e71eea2404791407f9dee37248134053818626b2026c1b702f60e92025c4cf0691010e53c81bf155d00f68a283850712123424d4027988e04cc57340038086087c328836f06e2088c3b481bb00060164174844f035e0ab40d0812505ea01fa001c76b0446) (q (ReplayFast.packedGroup 6 0xfe00b8041244e02d2003c2bf000e01240da4007857e00fc00b81af0576001c0fc80b8800f00c402c8007035e005c02e82bb098e00c40fc84d100f218e43498e58800f01740d782bb000e030403784d1098e00c403c8e5900b218e2003c0610062001a060c01703f102f636182e0816f0024072406587c60192026c4fb009902ce0e581fe815f00240e240138012004a02dc05b032102b602e818e813700243a640978ffa28ea049c7fd1541023e06988f8811b1bb422240898a220aaa042c01701d901ae0dc852080cf134490b406583ee0f1441a836105960c043ff89ae80c300c411b4049802e04140188130807b08ec124841d08be1cbc0d54011801200f400880490ab22ac2024c011007a00240d890dd0f8e1f4c01785591642054468b401185b200f413080090d4e04946978ceb1a562a741ac859f002203247ee836518b5004616c826119d62a740048d2f06b20494024818500221ebc0d881cc8093002416c82a7054201ac5be875317b9004604f80fd1f9a3c44039836503621384008403d801200f402485a100c21574032802f0cda03246318c5680cb0b6437d8067034901862d08d7d0f9a214c1d9800904de00bc37d829d1a09012601e800915361e2c54c403d807a1bfc088800905b21a9c09280491fda318c3524049809200f463181e6809300f400481cf005e19d463189ce807b002401e809b039e00bc336855918d500f62cc86ff02220ecc00487b506960b140178d3f0cda1564555400986e20022016ce7102ca3d92004c01702b2002401681b1007a012404791dd00c20c246dc80170612035416b812300f2005c0dc8d571aaa06b425189d90e5d018600b802d037a0b5a024c017005a0b5c024806108ca0eb2030c02d012e185c00b802d05ae00c401e80d700920c240d880d5012e00240ac802f0246033c7b980610d6a024c0848d81241a4db2024c049005a019438e815909f60d041c3842280cb005c01682d7006213b401e81b90eda192c313804909f612a412482ff0482035c0aa886e809300b404b8488807b06c4004803d22e61fa46cc86550e06056438d8382807b195400b80490ea600b416b8031012e06e41599303010a00f48899121075a04e2024c017005a0b5c01881b90012023c27d82b3010a32fc32086b6806f11ac204402d8caa056401b8651005a070c0928dff029a0eec0d88dc7091219048ab8009227e05640d5935d016d00b60168065001201240d887e90566048c03c81ac80db005c2c38d7f0ef10196325802d001201240d891dd0852023c0ac81db1416022408a80ad00da019405780b3275e1d4c06b808c8167002401680490362023c32591dd0852282c0ed8089022a02b40368065045902be0ac84e1045902b600b814b112600a4428847709d9022600b80090362056409880a509c2100a024c05f03623712016c017006e056419682210436006c48c80490262029401789ff01fe058c01680b280930cb411081b103a60f7c8ce81ea806f190400b82270e120ab41e080d3025100b608d82a71421002600b80090e86195427b801700121d0c32a81ef0c961db4016820f05be1cb423f8772805b005c00487430caa07bc32586410eda0f7402480890e5a0fd406981290559002600b81b1015e0c24052813103f200dc9268009005a04e201bc017036202b40578309065a00dc24440af802e02f40578031055a193c24440bd82b2318c05c40af98c606c40568159015e00dc35284010af20b8a01bc159012e00da057c1b1015a056419680af04420b7a059cf1302c23c32057c6170d4a10044888263026a3c340b38f1e815b195400b84ad07ba04f418e864b015a0b5c21480dc815b00c40d880ad063a261c0598567015e154436c40b381ae02be15981f703a102b625681590a260b6c05e4085a6060acc3ca404b91aa08349174047894e1d4a00bc04700a6005c0dd81b70ae6012c30b848f01d634e458993cf0165012e2a88653002e011c02985510aa605642a681b7163e35346968aaf10da025c3ea8d4f0f7a0ee4025936b19fd014e02e8d14808f06ec00b81b7008e342c583813500a60a5c15382a116ee2f541de8c632606039446b8d1880a7011c00b81bb1a16056454a8107036e2c1c09a8053010a02b406c84ad029e2354612872f021a3f4a056c047002e056454a86c30afe15cc2be839d09be0e6c56484170512025429086670dee384468d851110ca1f3a042c1bb1a1615346834053808e005c0dd8d0b02b22a5408381b7160e1b0c2bf8053073a137c0428d810faa1ef40568b770a221afc68d8b9f1a0d02b600b8159152a041c1da8430810b005c0dd8d0b07e205640db85830b0215fc2b9857d02460abc2a68d0707362b2420b824f0f9e09ac2904053808e005c0db8b0700a603043d74053808e005c0dd8d0b02b22a540db8b07026a16dc4ba809d05722dda023c01709aa014c0618085015a04d402382b9037606dc06c8987020e3e3a056c1bb025e03aa023c1bb002e011c2a88297010a0ef40db86550159021602981bb002e02bc0428297054e0a845c18b3506e22a2c43683df0e3629343ea825516821ef48838b96810b014c26a81bb036e031c0a78085019a04d406cc1072005033602981bb170603ac63083d90115031e05780530186135400b81270376005c0db82df020e185c7c78135130e) (ReplayFast.packedGroup 6 0x17400180790f4a019c0d780af008602fc61481bf07a20d3c01587c9034a0d046b6838108ee263c0b3402b81020014004811300a6005c02e80a500f2019c05780bf185206fc1a781af0086032414b80b305460f9c020812d028a04fc317811d005a038c115913d015230dc015402d8f8600b406f406782e606d41ea8067016602c406540af800600240078355069e039c49681be801f00ec03c8e670342003a00bc0050012044c0408053031e00bc05780b5002e06bc021809f23f21f343dd80f10caa01e205ac0bf018605cc0d78c290082010c0df812d013e167c8fc834f0f9a1f2c3de88530f8a20ac24580d9081603840b58109021e10240d24017800a00240de8016815f020400280090116010c08280ab837a0322045c0050012044c059802f031e47e447f87bd017e048c4158c2901b206fa040c00500120452022c1a113fa0112039c0791ce200ee1a084c7034900b687d80e6804700140048c8e801b03042074005800a185c00680ff00c6008c0a6802d1a32354426a8159018643cc5594023832a008c13680d507b627d401682b902b200ec333807302b601e40338d1880e7063c0178569149d00ee7c886c5019e3e4a011c195005a01bc1888073057204cc01d80c300463e448029173154d008e03982b9004601bc1ec802d09aa030c2e08c5f08f212ac0ad802f0326103c040800705da299a039cbf90cce0ef43a98219270901be6318c72805b0a5c153802d029a0ef49258c72805b00b4031c1b1031100b61508297005a00ee68b8bd107be1c6c0ac8c2302162a4a016c6cb05421b448b580c30b821f543ec87bd0f5a13342628159005e15940ad8ab31afa131c03180b4801b04f4002c02d022601cc0d7808b01563464057886500b200ec01e80ff000a03a40518d00800b1c3c38f80d30eea05dc27d80e50cba28c430f930901fa049c6148439000a003403790af006a0ce44cf40e9811e2e52057c0ab00e6022c0d780af011e199c68c81c31a0206dc14e83ab10ae32543e885e2815f063c0d78143149602bc2f187cd0f7a1eec41580f3017e03a461480d918e503a664680e9190e028c5aa40d987561152057cd0501d633a40518b7a815701cc0d7809381b229da045c073035e02ac06c808b017e144403981af015614cc0a1815b01a201e46b780930b3605b4698408b811602ae0ad80ab0a22050c03981af14ee2d5403c83b5013a259c084813b0699022e2888073035e14cc614814301160344049c15b00f202ac07b89670f760424087882f0276115462c408b80e606bc06c407381fe022c0b88d1900e617040618e130fb21eec3d681b501264b0c04a8d010093030c1ff829317f201245ca409385521b2c2668c86811714440ad80ab028605c40398d190b82030c23c407387aa32aa016c0d3005a132421a8d3a805b03fc0168d3b02b6144409b81b103ba199c0308ab3172a02741da82a7011600e40398b0c81173414039c079021e259a01cc2a7076a027418a808a805b0774113860f0cce06c43ba80d3031a01cc0168089243603f432e80930072039427d871b015d024e11983df052a083c715402d826e06c457b80d50292033c01680b914963c2a039cd0901262c442078cf0805b077434380cf029206c457b80d5026e3734113877501a6049c0e2807302d200b47cf82fd114a04ac09241c5826e06c406a8af7019e052421782a105723e4a0e1c9bd040203620e0cc630295036617980d8837f0e6407641bb88f603920dbc48125560a720d9c355069e23ea081c46d206d01b60818034802300d4036885108ee0392003c0070021032e00380ca82bf001c0af41ad800e115a0d2c0070931005e00b844e8017001c00540ab800e02aa028c00700a105c600381708337005c2514193800e066a0c8c007080d063e003839c831b005c156418b802e0eda0b9c00702e5062600384d28057001c0154185802e34320bdc017071505be003831a82cf005c27b4161800e28420aac007056105460038262829f001c465414d800e273a0a4c0070685050e00385ba827b001c1be4139800e07ca048c007012104c60038578825f005c0c6412b802e081a094c017119d049e00b81d48087001c0214121800e382a08ec0170ee502060038080815f001c057411b802e463a08ac007194d04460038bf4820f001c69640ff800e353207ec0070d4503be00386a481db001c63740eb800e34a2074c0071945039e0038c3c81cb005c2c640e3800e2e3a06fc007172103760038aae81b3001c55540d7800e0b02067c00701ad03360038cfe8193005c09840c78bfa104a043c175010d03061ae8cac816302c402440b5801230ac38d8bda810b05d404240b3800e29b2043c1e500490216413802480df005c27d91e727261512031c007045d01860038009045d017600b830880930d8c01240078ca6001a020c017126100c61f2831e800f005c0fc80850082056400380b918c606c49378dc3029600bc4ff803100f2135c74a8049019e185a024c04102b2001c05c8c630362131c0188059161a04cc62e4007802e00c416b80410362001c381804100f2131c0428159006200bc26b8e59013e2a7a003c041000e02140ac8031165e00bc0e184d700c6194404286a7008205640188007165e070c263821b0446110406f80b30ec630aa020c01700620ab409881b9010d)))) (q (q (ReplayFast.packedGroup 6 0x7740be8017000e0dac0734017800600740118033034e033402080250022103c04f801700ee01d4061850907ee1194235803b1e0a3c0c2a9861b0bda031a01dc005004600cc00e81a7019a119402086a9004a05f40ca80830172370c9378c6303820eb4028816f016d00ce001801101861d8c019803b1f36010c022c1b90191010e0ca802502fa004406181b50086225c7b14043803a00940be836b02c100ee011805d031d00ce0198003032a004406a8763003a00940be8191019a240404f840f1e86199c0da83f707e607748848130802f008c00e80250022162c00b4039832a011a011c55f00050076001855f004600ec00e4023804a05f40ca8023006606d401d8025002207745b686670071008e012803b002213542e0851100462f1c35582a1230a22640278e3f0faa15941bb87bd02ca060a011c5110112008a020c0250022030c2e085bd19ea0dd442e87dd1c2500ee0128011013e103c36286cf0b7a0dd4961402f85ca0096012815901ba000c0128011018613543c58ab5005e2a442888a4d054e00ec3ec87bb01ea017403c403b80060094008878b156a00bc5488511149a0b3c52c80c30b8245ac0cc894914e100be00884d5018617041ff8a59011229340b182a7033a03cc1bd83750f721fdc3d94025804a09e40018139000a000c0ba81050f32004426a80c30b8206543ba92db198e183c017803b0c6e0ffc5da808507c603f45ab80270bde197432f80a101ca1c944ba84fb062500ee00192db005e331c0828799002214445ab82cf176a032400287750352129437683930d2e14640468065263100be0178033800601742af402f80061e646238003198e1e64008916b02661f5c40b802f0e4218dc6088cfd033e07b421687fd0e62097a017c003005b1e642ac8c94804b045400280030ec6004406185c107aa47cc3ec87d310061eb44148a51004a03b406e813d01be1dd428880850322033408880b308f211d41f684c306ee09fc2a9805a804b037400280030ec60f5400891f30fa620a4528813d01be331c01581070e42039c01280b3049500460018011152a05640564023800618dc0664011804600440014023800a00b4172802300ba0184138402380060b94011802d0ec6089c38781dd0eea06e40be80b9032e048430f802f09f6039453a83f71b3d00be12b8002805b341c015c5590005009e06582a9054e2d5a011c0030022014c001808f0cce008c0568ce301120b0c5ea402380061444008c9db00a500360ec8304800b1d54001c0051a3200440d880051646000c02e800c802f0174066400d8022005c0ee8667001a0014559840f1a01000e2a88002802f005c008800500c5005e0028d19000616fc43687d90f5a030c00b842119ea007602e802e802f00340028ab3002e0ee46a84017800a0034559800310da1f543de80c30b7e120401780ff002e1354365805d07b211e200bc005001a0044559800310da1f543de8d510f5601bc0684011800a04f40c6801d002e004200ec00d000a024a00bc005002e13246558865000a34641d58c3f021a0074288808f0012340200ec3ab055200340028d1901a22e544b380a300f201546804011800a0264001400d835e001468c8159000a05c4008815900060414064800d099247cc09a87d90f76005c154856b012a00140244017800a03fa008c003020a032400880cd034e1542008c159001a001415481710892340408081050192069c03c400d800a32aa004c667036d001600280ab01a600240dc81a50a9a000a002c00300ba1542001c0050012005c02e800d0006044c16a84c71929000e00680170a22001402e800902260b5400184c70121000e00e8005002e0174001800d0a22002408982d507ae06d409280790022035c51f8221132a09dc73e4011800a0024089801700ba0034288800307ae0b5400e81250f4a0634505801b13c6040c11c80d32446190408e8157002100760028017001a0f342424017800a00340de818c801f0ec40db400d800a00240898017001e008c00681af008600740178027036e0ee465640278012030200ec0050012044c02e803b000a00240898017001e008c0068027003a1b3c14b805d014a03243208033093e484405e8e2d22b5009e002805d00f2000c0048113002e003c011800d019e2ed40a780c5008a01ca00ec0050012044c00b800f0046003426a805d00f200240d78043195a105404a801d0f9a1eec07a80bf1852061c0208c47038e04b426381a5023e0b24608401d8012441c9a58c1102120c94183400d89aa00240b980c30b82003402e8079036a22645da802718be391c62387b71a3a0072013c2a701622d5a006c00902e6170406184d5005e00341ff8043176a009c15386cb16ae33d4043885d0fba0602013c009195a05cc0618027004a2d5c1498e392205009e004817301f2009c2b5809501420d8c5ab400f802e001400482a90f26346c26a800f02e611441ea91f30186067423c87d90fa6025402e87bb0f5a20a401782931296212c5cb8bfb06c63102007c017000a002408987931a36135415481af0086003c017808b016a23fa007c7930366002402e800300f2029406481af136e05dc3c982a9001e02fc0628c2917f606fc02083d113a604b4524882d06821f146b6816b070205ec0268109092e18ea00bc0050012044c0408053002e) (ReplayFast.packedGroup 5 0x8c00b800f0002026c0ee871f23e201742f38c6301f9006623680c88017001c01180170002003c04d83dd0dd6002443283bb05961c8c1af8019245e2584792801502f213fc0bf84bf02b200342ab800b007e00762c881511221005e000800f01360f7400983bb002e48bc1af8019841a0fe200bc001001e004c1dd809b07ba00244b084ad00be3c94199801502f209a42ab8b99042a01a2009c0052632004a007c0050012000400b801107ba003c00c89611e4a0b441b2833d041a082413489650d4d0066002800f0002002400b801107ba00647f786a726320774307805705a60cfa007c0070002002400b8011003a00640118045034e00940ee8667004e025c57f8ad3001e2bd2013c55300050096003800503110076011800912c23c94237817e802f008c00b825f08ce016200bc0230012005c00d82b708ce01b42a4401b800e00140048188802f001400083dd002e1a9c1dd801906be05041fc800106be0eec25e821503ea435200bc0050046000409b81dd056e183c2338549006a050437681f50e5609a410a88d4802700143538fef078202ea008c013000e000c08c8b12801306c4000c001000a001c0d78170800300240008a78801300140038171000600040d7879901b9000600180a70006157c002817d036a000400b814706e6000c008801d0011005e0be80170022034c004801b004a00e454380b914a6062a012c00102fa00440178465075a01c200dc223000305f40da8017004a29d40088643000205140a3801b005a001406983cb011e0c5c4a8920f0052046a00dc18d00210006002864302fa06d40128017004e11a4109821b00fa000409781ab025200c41f2833b003638344cc8460804f000c00b801101a600240be818b0ec600e405c8a88804b000c00b801102fa00945298221043e0cb4019803b004e01063b18a888077034c0c5403982ba000a019c0b904b2078c6928740805f0adc0084025804a00b60018017001205f43cc81ac804f027c04e8b6c804b0044047801700221dd4069868704a2049c0018011079600240be8317036a1e940d1814702a642bc00ec8650059005e0ad80228013002401581068013000c0028115075605f4011805d019a0044004886501ce04348fc87cb101e057c1ad8053004e06dc03f83568013023c00480528023001409e4007804600740128011032a00cc0d380cd081e010433386a9000e035401781dd007204c2003c02502fa06540da8025002200740118033034e03342078667013e05f406181dd002e011c05c82b9008600ec00380e6808f000c3b18f00808707644304017803a008c01981a7019a0094008840f0cce)) (q (ReplayFast.packedGroup 3 0x1644020400b801a219400d4009800e0024005802b1619002e00580230372003c35080c8801f008c03d800b0012003c79280fb227e092410e841b08c6007c12f400f83720324011800b00120004236806b049213fc008815900963fc2006c003000e002400b400b800e004c011800b001e1bac004800106d60064012872302b2007c00a8117059a12fc25d800d01de007200fc4fb037201ec03e8367003e009c02b87790375009e21c874702960eb2012c00f0bee006600380030026002443280178ab22c32009c0230016003c0008013037213ec00c807d071e008c000843502b21cbc0c2400b800a003c0058955000a) (q (ReplayFast.packedGroup 2 0xc2af8007000a000400a800b002604940ad868100321cbc6cc8017000600240008a7507ee1d8c6e08d6b01b6367a00cc00500b200841d6401782aa062200ac0050016004c09280590a3e44fc1d6828b0c66262c002851f024a483c51782ff049200f417583670335004e0ac8000801f001c001800900ba) (ReplayFast.packedGroup 1 0x340dc80c9000206c400180050aa6157c01b8006800b00040d88001000a00440058013000a144c011805d0d0200041b28c63001d001e0038b12800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33209 : (runProg 6 (evenMask 217) (s33209,get4 s33209 0) p33209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h80 h84 h103 h108 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33209 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3538,Z7334,(R u1 Z18 1)⟩,⟨Z980,(R (R Z4670 u63 63) u127 127),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5593,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6382,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3843,Z7650,(R u1 Z195 1)⟩,⟨Z1172,(R (R Z5156 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1936,Z5714,Z1936,Z1936⟩,⟨Z2763,Z6755,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),Z4247,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,(R Z5287 u103 103),Z1352,Z1352⟩,⟨(R u109 Z2121 109),(R (R Z5815 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2967,Z6890,Z2967,Z2967⟩⟩,⟨⟨(R Z693 u16 16),Z4506,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1479 29),Z5495,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2320 109),Z6018,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u128 128),Z7087,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z7368,Z35⟩,⟨(R u116 (R u84 Z1034 84) 116),(R (R Z4718 u63 63) u127 127),(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨Z1756,(R Z5627 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6478,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3881,Z7697,(R u8 Z263 8)⟩,⟨(R u8 Z1211 8),Z5180,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1963,(R (R Z5746 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2782,Z6797,Z2782,Z2782⟩⟩,⟨⟨(R Z506 u76 76),Z4354,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1381,Z5310,Z1381,Z1381⟩,⟨(R Z2183 u108 108),(R (R Z5842 u63 63) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2991,Z6927,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4550 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1498 93),Z5526,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6059,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,Z7125,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,Z7522,(R u65 Z68 65)⟩,⟨Z1111,Z5092,Z1111,Z1111⟩,⟨(R Z1814 u103 103),(R (R Z5652 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 (R u84 Z2663 84) 116),Z6570,(R u116 (R u84 Z2663 84) 116),(R u116 (R u84 Z2663 84) 116)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4158 u103 103),Z7746,(R u8 Z308 8)⟩,⟨(R Z1251 u72 72),Z5225,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1996,Z5771,Z1996,Z1996⟩,⟨(R (R Z2839 u103 103) u127 127),Z6824,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z554,Z4406,Z554,Z554⟩,⟨Z1410,(R (R Z5442 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨Z3034,Z6983,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4592 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),Z6126,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3401,Z7180,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,Z7594,(R u65 Z117 65)⟩,⟨Z1142,Z5120,Z1142,Z1142⟩,⟨(R u116 Z1847 116),(R (R Z5697 u63 63) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2719 113),Z6734,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4198,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1321,(R (R Z5257 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u8 Z2050 8),(R Z5792 u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u116 Z2885 116),Z6848,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4456,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u84 Z1441 84),(R (R Z5472 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2263 44),Z5974,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u44 Z3068 44),Z7042,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4635 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1582 93),Z5573,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6198,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7249,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z7340,(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z4694,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5601,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6402,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3855,Z7657,(R u65 Z226 65)⟩,⟨Z1193,Z5160,Z1193,Z1193⟩,⟨Z1945,(R (R Z5724 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2770,Z6761,Z2770,Z2770⟩⟩,⟨⟨Z459,Z4314,Z459,Z459⟩,⟨Z1356,Z5295,Z1356,Z1356⟩,⟨Z2136,(R Z5825 u103 103),Z2136,Z2136⟩,⟨Z2973,Z6896,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z708 80),Z4514,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1486 93),Z5501,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6034,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z7107,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7489,(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R (R Z4726 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5633,Z1762,Z1762⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6496,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z283,Z4122,Z7708,Z283⟩,⟨(R u8 Z1221 8),(R (R Z5186 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1969,Z5750,Z1969,Z1969⟩,⟨Z2787,Z6804,Z2787,Z2787⟩⟩,⟨⟨Z510,Z4362,Z510,Z510⟩,⟨Z1391,Z5422,Z1391,Z1391⟩,⟨Z2187,Z5847,Z2187,Z2187⟩,⟨Z2995,Z6948,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z759 80),(R Z4558 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1502 29),Z5535,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6082,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,Z7133,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3651,Z7534,Z87⟩,⟨Z1118,Z5098,Z1118,Z1118⟩,⟨Z1819,(R (R Z5671 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u116 Z2668 116),Z6713,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z326,Z4167,Z7772,Z326⟩,⟨(R u29 Z1267 29),Z5230,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨(R u64 Z2848 64),Z6829,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z558,(R (R Z4418 u63 63) u127 127),Z558,Z558⟩,⟨Z1414,Z5454,Z1414,Z1414⟩,⟨(R Z2239 u108 108),(R (R Z5868 u63 63) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3046 u127 127),Z6992,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4606,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5559 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6138,Z2435,Z2435⟩,⟨Z3452,Z7212,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,Z7608,(R u65 Z127 65)⟩,⟨Z1146,Z5125,Z1146,Z1146⟩,⟨(R u116 Z1854 116),(R (R Z5701 u63 63) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2742,Z6738,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z366 8),Z4214,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1328,Z5268,Z1328,Z1328⟩,⟨Z2073,Z5799,Z2073,Z2073⟩,⟨(R u49 Z2908 49),Z6854,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4464,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u84 Z1448 84),Z5476,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2303 45),Z5984,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u116 Z3087 116),Z7055,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z934,(R Z4643 u103 103),Z934,Z934⟩,⟨Z1606,Z5577,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6224,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z7263,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,Z7345,(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1024 84) 116),Z4704,(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨Z1735,(R (R Z5607 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6434,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,Z7679,(R u65 Z239 65)⟩,⟨Z1198,(R (R Z5164 u63 63) u127 127),Z1198,Z1198⟩,⟨Z1949,Z5734,Z1949,Z1949⟩,⟨Z2774,Z6769,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z475 12),Z4330,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1360,Z5300,Z1360,Z1360⟩,⟨Z2156,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2156,Z2156⟩,⟨Z2979,Z6905,Z2979,Z2979⟩⟩,⟨⟨Z715,Z4526,Z715,Z715⟩,⟨(R u93 Z1490 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6046,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3278 64),Z7113,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7501,(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R (R Z4731 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1786,(R (R Z5642 u63 63) u127 127),Z1786,Z1786⟩,⟨(R u113 Z2614 113),Z6524,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z293,Z4136,Z7733,Z293⟩,⟨Z1231,Z5190,Z1231,Z1231⟩,⟨Z1973,Z5754,Z1973,Z1973⟩,⟨(R Z2812 u63 63),Z6810,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4368 u63 63) u127 127),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1395,Z5427,Z1395,Z1395⟩,⟨(R u44 Z2198 44),(R (R Z5851 u63 63) u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2999,Z6956,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z813 80),Z4576,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1506 29),Z5539,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6103,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3339,Z7147,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,Z7569,(R u1 Z92 1)⟩,⟨Z1125,Z5108,Z1125,Z1125⟩,⟨Z1825,(R Z5682 u103 103),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2672 84) 116),Z6719,(R u116 (R u84 Z2672 84) 116),(R u116 (R u84 Z2672 84) 116)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4182,Z7789,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z5240,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2037 8),(R (R Z5782 u63 63) u127 127),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u64 Z2860 64),Z6835,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4426,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1420,Z5459,Z1420,Z1420⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5872 u63 63) u127 127),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R Z3050 u127 127),Z7004,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z905 u20 20),Z4616,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5563 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2476 80),Z6164,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3458,Z7229,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3765,Z7635,Z139⟩,⟨Z1151,(R (R Z5137 u63 63) u127 127),Z1151,Z1151⟩,⟨(R u116 Z1863 116),Z5705,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2750,Z6744,Z2750,Z2750⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4226,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1336,Z5275,Z1336,Z1336⟩,⟨(R (R Z2081 u72 72) u103 103),Z5804,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2934 113),Z6861,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4470,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1457 84),(R Z5484 u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2312 45),Z5992,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7060,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1640 80),Z5581,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2516 113),Z6248,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z7307,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3581,Z7354,(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1030 84) 116),(R (R Z4708 u63 63) u127 127),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨Z1751,(R (R Z5616 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6458,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3876,Z7689,(R u8 Z258 8)⟩,⟨Z1203,Z5174,Z1203,Z1203⟩,⟨Z1954,(R (R Z5742 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2778,Z6775,Z2778,Z2778⟩⟩,⟨⟨Z502,(R Z4338 u103 103),Z502,Z502⟩,⟨Z1370,(R (R Z5306 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2172,(R (R (R Z5836 u63 63) u103 103) u127 127),Z2172,Z2172⟩,⟨Z2986,Z6912,Z2986,Z2986⟩⟩,⟨⟨(R Z746 u16 16),Z4539,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1494 93),Z5516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z6055,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3282 64),Z7119,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7509,(R u65 Z64 65)⟩,⟨Z1096,Z5064,Z1096,Z1096⟩,⟨Z1799,(R (R Z5646 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u116 Z2659 116),Z6538,(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨(R Z297 u72 72),Z4152,Z7739,(R Z297 u72 72)⟩,⟨(R u84 Z1238 84),Z5213,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1980,(R Z5766 u103 103),Z1980,Z1980⟩,⟨(R Z2835 u127 127),Z6818,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z524,(R Z4390 u103 103),Z524,Z524⟩,⟨Z1405,Z5434,Z1405,Z1405⟩,⟨Z2229,(R (R Z5859 u63 63) u127 127),Z2229,Z2229⟩,⟨(R Z3025 u63 63),Z6973,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4587 u63 63) u127 127),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1510 29),(R Z5543 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),Z6118,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3393,Z7165,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,Z7579,(R u1 Z103 1)⟩,⟨Z1137,(R (R Z5114 u63 63) u127 127),Z1137,Z1137⟩,⟨(R u44 Z1833 44),Z5690,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2682 49),Z6723,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4187 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨(R u8 Z2045 8),Z5786,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2876,Z6843,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z568 12),Z4449,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1429 12),Z5464,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5962,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7029,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4622 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),Z5567,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),Z6186,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3464,Z7240,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3816,Z7643,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1160,(R (R Z5147 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R Z5709 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6751,Z2757,Z2757⟩⟩,⟨⟨Z429,Z4240,Z429,Z429⟩,⟨Z1345,Z5281,Z1345,Z1345⟩,⟨Z2107,Z5809,Z2107,Z2107⟩,⟨Z2958,Z6879,Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4490,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5490,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z6010,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7083,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z968 84),Z4662,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1654 u128 128),(R (R Z5585 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),Z6354,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3531,Z7320,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3540,Z7335,(R u65 Z19 65)⟩,⟨Z988,(R (R Z4671 u63 63) u127 127),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5595,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6384,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3847,Z7652,(R u1 Z207 1)⟩,⟨Z1184,(R Z5157 u103 103),Z1184,Z1184⟩,⟨Z1937,(R (R Z5716 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2764,Z6756,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4250 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,(R Z5288 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2969,Z6891,Z2969,Z2969⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4510 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z6022,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3206 u128 128),Z7091,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,Z7375,(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1035 84) 116),(R (R Z4719 u63 63) u127 127),(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨Z1759,(R Z5629 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2591 49),Z6482,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z3887,Z7700,Z267⟩,⟨(R u8 Z1215 8),(R (R Z5182 u63 63) u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1965,Z5747,Z1965,Z1965⟩,⟨Z2783,Z6798,Z2783,Z2783⟩⟩,⟨⟨(R Z507 u76 76),Z4356,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1383,(R (R Z5311 u63 63) u127 127),Z1383,Z1383⟩,⟨(R Z2184 u108 108),Z5843,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2992,Z6930,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4551 u63 63) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1499 93),Z5527,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6062,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z7128,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,Z7523,(R u65 Z69 65)⟩,⟨Z1114,Z5093,Z1114,Z1114⟩,⟨Z1815,Z5658,Z1815,Z1815⟩,⟨(R u116 (R u84 Z2664 84) 116),Z6582,(R u116 (R u84 Z2664 84) 116),(R u116 (R u84 Z2664 84) 116)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4159 u103 103),Z7760,(R u8 Z309 8)⟩,⟨Z1254,Z5226,Z1254,Z1254⟩,⟨Z1999,Z5772,Z1999,Z1999⟩,⟨Z2840,Z6825,Z2840,Z2840⟩⟩,⟨⟨Z555,Z4408,Z555,Z555⟩,⟨Z1411,Z5445,Z1411,Z1411⟩,⟨(R Z2236 u108 108),(R (R Z5865 u63 63) u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3035,Z6984,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4594,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6127,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3433,Z7202,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,Z7597,(R u65 Z118 65)⟩,⟨Z1143,Z5121,Z1143,Z1143⟩,⟨Z1848,Z5698,Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z6735,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4202,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1322,Z5258,Z1322,Z1322⟩,⟨Z2067,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2067,Z2067⟩,⟨(R Z2890 u128 128),Z6851,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u12 Z579 12),Z4458,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1443,(R Z5473 u103 103),Z1443,Z1443⟩,⟨(R u45 Z2297 45),Z5978,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7045,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨Z926,(R Z4638 u103 103),Z926,Z926⟩,⟨(R u93 Z1590 93),Z5574,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6202,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,Z7254,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z7341,(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1019 84) 116),Z4696,(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6408,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,Z7658,(R u65 Z227 65)⟩,⟨Z1195,Z5161,Z1195,Z1195⟩,⟨Z1946,(R Z5726 u103 103),Z1946,Z1946⟩,⟨Z2771,Z6762,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z462 12),Z4316,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1357,Z5296,Z1357,Z1357⟩,⟨(R u44 Z2150 44),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2975,Z6897,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z709 80),Z4516,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1487 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6035,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3275 64),Z7108,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7490,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R (R Z4727 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,Z5635,Z1763,Z1763⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6500,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z290,Z4130,Z7709,Z290⟩,⟨(R Z1223 u20 20),Z5187,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1970,(R (R Z5751 u63 63) u127 127),Z1970,Z1970⟩,⟨Z2797,Z6806,Z2797,Z2797⟩⟩,⟨⟨(R Z511 u76 76),Z4364,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1392,Z5424,Z1392,Z1392⟩,⟨(R Z2188 u108 108),Z5848,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2996,Z6950,Z2996,Z2996⟩⟩,⟨⟨Z776,(R Z4559 u103 103),Z776,Z776⟩,⟨(R u29 Z1503 29),Z5536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6084,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,Z7134,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3654,Z7559,Z88⟩,⟨Z1119,Z5099,Z1119,Z1119⟩,⟨(R u44 Z1820 44),Z5674,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u116 (R u84 Z2669 84) 116),Z6714,(R u116 (R u84 Z2669 84) 116),(R u116 (R u84 Z2669 84) 116)⟩⟩,⟨⟨Z340,Z4170,Z7773,Z340⟩,⟨(R u93 Z1281 93),Z5231,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,(R (R Z5778 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u64 Z2849 64),Z6830,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4419 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1416 12),Z5455,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2240 u108 108),Z5869,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3047 u127 127),Z6993,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z883,Z4607,Z883,Z883⟩,⟨(R u93 Z1535 93),(R Z5560 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6150,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3454,Z7216,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7625,(R u65 Z128 65)⟩,⟨Z1147,(R (R Z5126 u63 63) u127 127),Z1147,Z1147⟩,⟨(R u116 Z1856 116),Z5702,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2744,Z6739,Z2744,Z2744⟩⟩,⟨⟨(R u8 Z369 8),Z4216,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1329,(R Z5269 u103 103),Z1329,Z1329⟩,⟨(R (R Z2078 u72 72) u103 103),Z5800,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),Z6858,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4466 u63 63) u127 127),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u84 Z1450 84),Z5478,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2304 45),Z5986,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u116 Z3093 116),Z7056,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z936,(R Z4644 u103 103),Z936,Z936⟩,⟨(R u64 Z1624 64),Z5578,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2513 113),Z6238,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z7269,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7350,(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1025 84) 116),(R (R Z4705 u63 63) u127 127),(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨Z1736,Z5608,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6450,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3873,Z7680,Z244⟩,⟨Z1199,(R Z5169 u103 103),Z1199,Z1199⟩,⟨Z1950,Z5735,Z1950,Z1950⟩,⟨Z2775,Z6770,Z2775,Z2775⟩⟩,⟨⟨Z478,Z4332,Z478,Z478⟩,⟨Z1362,(R (R Z5302 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2161,(R Z5832 u103 103),Z2161,Z2161⟩,⟨Z2983,Z6906,Z2983,Z2983⟩⟩,⟨⟨Z722,Z4530,Z722,Z722⟩,⟨(R u93 Z1491 93),Z5506,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6048,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3279 64),Z7114,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7502,(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R Z4732 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1788,Z5643,Z1788,Z1788⟩,⟨(R u113 Z2615 113),Z6528,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4138,Z7736,(R Z294 u72 72)⟩,⟨(R u84 Z1232 84),(R (R Z5191 u63 63) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1974,(R (R Z5760 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2817,Z6813,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z518 12),Z4378,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1396,Z5428,Z1396,Z1396⟩,⟨(R u44 Z2199 44),(R (R Z5852 u63 63) u127 127),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3003,Z6960,Z3003,Z3003⟩⟩,⟨⟨(R u80 Z819 80),Z4578,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1507 29),Z5540,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6106,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3361,Z7148,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,Z7570,(R u1 Z100 1)⟩,⟨Z1128,Z5109,Z1128,Z1128⟩,⟨(R u44 Z1827 44),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u116 (R u84 Z2673 84) 116),Z6720,(R u116 (R u84 Z2673 84) 116),(R u116 (R u84 Z2673 84) 116)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4183,Z7810,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5241,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2039 8),Z5783,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u116 Z2867 116),Z6837,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4438 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1423 12),Z5460,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5954,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z3051 u127 127),Z7011,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4618 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5564 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6170,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3460,Z7230,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3767,Z7638,Z141⟩,⟨Z1154,Z5141,Z1154,Z1154⟩,⟨(R Z1866 u108 108),(R (R Z5706 u63 63) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2752,Z6745,Z2752,Z2752⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4230,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1337,(R (R Z5276 u63 63) u127 127),Z1337,Z1337⟩,⟨(R Z2082 u72 72),(R (R Z5806 u63 63) u127 127),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2939 113),Z6874,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4474,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1462 u76 76),(R Z5485 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2313 109),Z5994,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7064,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z960 u20 20),Z4651,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1644 80),Z5582,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2517 113),Z6250,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z7308,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3585,Z7357,(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1031 84) 116),Z4710,(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨Z1752,Z5618,Z1752,Z1752⟩,⟨(R u49 Z2587 49),Z6462,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3877,Z7692,(R u8 Z259 8)⟩,⟨(R u8 Z1204 8),Z5175,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1957,Z5743,Z1957,Z1957⟩,⟨Z2779,Z6777,Z2779,Z2779⟩⟩,⟨⟨Z503,(R Z4340 u103 103),Z503,Z503⟩,⟨Z1374,Z5307,Z1374,Z1374⟩,⟨Z2179,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2179,Z2179⟩,⟨Z2987,Z6913,Z2987,Z2987⟩⟩,⟨⟨(R Z747 u16 16),Z4542,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1495 93),Z5519,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6056,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3283 64),Z7120,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7510,(R u65 Z65 65)⟩,⟨Z1101,Z5067,Z1101,Z1101⟩,⟨Z1800,Z5648,Z1800,Z1800⟩,⟨(R u116 Z2660 116),Z6550,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z298,Z4154,Z7743,Z298⟩,⟨(R u84 Z1240 84),Z5218,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1983,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1983,Z1983⟩,⟨(R Z2836 u103 103),Z6819,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z531,Z4401,Z531,Z531⟩,⟨Z1407,Z5436,Z1407,Z1407⟩,⟨Z2231,(R (R Z5861 u63 63) u127 127),Z2231,Z2231⟩,⟨Z3028,Z6974,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4588 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1527 93),Z5545,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6120,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3395,Z7167,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,Z7588,(R u1 Z104 1)⟩,⟨Z1138,Z5116,Z1138,Z1138⟩,⟨(R u44 Z1836 44),Z5691,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),Z6726,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4188 u63 63) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1309,Z5249,Z1309,Z1309⟩,⟨(R u8 Z2046 8),(R (R Z5787 u63 63) u127 127),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u116 Z2878 116),Z6844,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4450,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u12 Z1432 12),(R Z5465 u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5964,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u64 Z3059 64),Z7037,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4626 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),Z5569,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6190,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7244,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3818,Z7644,(R u84 Z177 84)⟩,⟨Z1161,Z5148,Z1161,Z1161⟩,⟨(R u109 Z1917 109),Z5710,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2758,Z6752,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z434 65),Z4242,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5283,Z1348,Z1348⟩,⟨(R u109 Z2110 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2959,Z6887,Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4494,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),Z5491,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6012,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z7084,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z969 84),Z4664,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5586 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6356,Z2522,Z2522⟩,⟨Z3533,Z7328,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3542,Z7338,(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),(R (R Z4672 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5597 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6386,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z218,Z3852,Z7655,Z218⟩,⟨Z1186,Z5158,Z1186,Z1186⟩,⟨Z1940,Z5719,Z1940,Z1940⟩,⟨Z2768,Z6759,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4251 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,(R Z5289 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2128 109),(R Z5820 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2970,Z6892,Z2970,Z2970⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4511 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1484 93),Z5499,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6024,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3207 u128 128),Z7095,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,Z7390,(R u1 Z37 1)⟩,⟨(R u84 Z1036 84),(R (R Z4720 u63 63) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1760,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1760,Z1760⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6486,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z281,Z3888,Z7701,Z281⟩,⟨Z1216,Z5184,Z1216,Z1216⟩,⟨Z1966,Z5748,Z1966,Z1966⟩,⟨Z2784,Z6801,Z2784,Z2784⟩⟩,⟨⟨(R Z508 u76 76),Z4358,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1388,(R (R Z5312 u63 63) u127 127),Z1388,Z1388⟩,⟨(R Z2185 u108 108),Z5844,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2993,Z6946,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4552 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1500,(R (R Z5531 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6066,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z7129,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z7526,(R u65 Z70 65)⟩,⟨Z1116,Z5096,Z1116,Z1116⟩,⟨(R Z1817 u103 103),Z5660,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 Z2666 116),Z6610,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R u8 Z310 8),Z4162,Z7761,(R u8 Z310 8)⟩,⟨(R u29 Z1255 29),(R Z5227 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,(R (R Z5773 u63 63) u127 127),Z2001,Z2001⟩,⟨(R u64 Z2842 64),Z6826,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z556,Z4412,Z556,Z556⟩,⟨Z1412,Z5449,Z1412,Z1412⟩,⟨(R Z2237 u108 108),Z5866,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3041,Z6987,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4602,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5556,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6130,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3434,Z7203,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,Z7600,(R u65 Z125 65)⟩,⟨Z1144,Z5122,Z1144,Z1144⟩,⟨(R u116 Z1850 116),Z5699,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2731,Z6736,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z363 8),Z4206,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1323,Z5265,Z1323,Z1323⟩,⟨Z2068,Z5797,Z2068,Z2068⟩,⟨Z2893,Z6852,Z2893,Z2893⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4460,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u84 Z1444 84),Z5474,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),Z5980,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u116 Z3080 116),Z7049,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z927,(R Z4640 u103 103),Z927,Z927⟩,⟨(R u93 Z1591 93),Z5575,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6214,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z7255,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,Z7343,(R u65 Z24 65)⟩,⟨(R u84 Z1021 84),Z4698,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1723,Z5603,Z1723,Z1723⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6418,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7662,(R u65 Z232 65)⟩,⟨Z1196,Z5162,Z1196,Z1196⟩,⟨Z1947,(R Z5729 u103 103),Z1947,Z1947⟩,⟨Z2772,Z6767,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z471 12),Z4318,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1358,(R (R Z5297 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u44 Z2151 44),(R Z5828 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2976,Z6901,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z711 80),Z4518,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1488 93),Z5503,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6036,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3276 64),Z7109,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7492,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R (R Z4728 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6514,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z291,Z4132,Z7710,Z291⟩,⟨(R u84 Z1228 84),Z5188,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1971,(R (R Z5752 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2803,Z6807,Z2803,Z2803⟩⟩,⟨⟨Z512,(R (R Z4366 u63 63) u127 127),Z512,Z512⟩,⟨Z1393,Z5425,Z1393,Z1393⟩,⟨Z2189,(R (R Z5849 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2997,Z6951,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z806 80),Z4562,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1504 29),Z5537,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6086,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,Z7137,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,Z7567,(R u1 Z89 1)⟩,⟨Z1121,(R (R Z5101 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1822,Z5675,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2670 84) 116),Z6715,(R u116 (R u84 Z2670 84) 116),(R u116 (R u84 Z2670 84) 116)⟩⟩,⟨⟨Z343,Z4178,Z7774,Z343⟩,⟨(R u93 Z1286 93),Z5232,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z5780,Z2033,Z2033⟩,⟨(R u64 Z2854 64),Z6831,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4420 u63 63) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1417,Z5457,Z1417,Z1417⟩,⟨(R u44 (R u12 Z2246 12) 44),(R (R Z5870 u63 63) u127 127),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z3048 u127 127),Z6996,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z900,Z4612,Z900,Z900⟩,⟨(R u93 Z1536 93),(R Z5561 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6154,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3455,Z7227,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7633,(R u65 Z129 65)⟩,⟨Z1148,Z5133,Z1148,Z1148⟩,⟨Z1857,Z5703,Z1857,Z1857⟩,⟨Z2748,Z6740,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z372 8),Z4218,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1330,Z5271,Z1330,Z1330⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5801 u63 63) u127 127),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z6859,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4467 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1452,(R (R Z5480 u63 63) u127 127),Z1452,Z1452⟩,⟨(R u45 Z2306 45),Z5988,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7057,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z953,(R (R (R Z4646 u63 63) u103 103) u127 127),Z953,Z953⟩,⟨(R Z1627 u16 16),Z5579,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2514 113),Z6246,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,Z7284,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z7351,(R u65 Z28 65)⟩,⟨(R u84 Z1027 84),(R (R Z4706 u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1737,Z5610,Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6452,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3874,Z7683,Z247⟩,⟨Z1200,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1200,Z1200⟩,⟨Z1951,(R (R Z5737 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2776,Z6771,Z2776,Z2776⟩⟩,⟨⟨Z492,Z4334,Z492,Z492⟩,⟨Z1368,Z5304,Z1368,Z1368⟩,⟨Z2170,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2170,Z2170⟩,⟨Z2984,Z6907,Z2984,Z2984⟩⟩,⟨⟨Z724,Z4534,Z724,Z724⟩,⟨(R u93 Z1492 93),(R (R Z5507 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6050,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3280 64),Z7116,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7503,(R u65 Z62 65)⟩,⟨Z1091,Z5058,Z1091,Z1091⟩,⟨Z1789,Z5644,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6534,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4142,Z7737,(R Z295 u72 72)⟩,⟨(R u84 Z1234 84),(R (R Z5192 u63 63) u127 127),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1975,(R Z5762 u103 103),Z1975,Z1975⟩,⟨Z2820,Z6815,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z519 12),Z4384,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1400,(R (R Z5430 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2203,Z5854,Z2203,Z2203⟩,⟨Z3009,Z6971,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4580,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6108,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3382,Z7150,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,Z7576,(R u1 Z101 1)⟩,⟨Z1131,Z5110,Z1131,Z1131⟩,⟨(R u44 Z1829 44),Z5688,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u116 (R u84 Z2674 84) 116),Z6721,(R u116 (R u84 Z2674 84) 116),(R u116 (R u84 Z2674 84) 116)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4184,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),Z5244,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2040 8),Z5784,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2869,Z6839,Z2869,Z2869⟩⟩,⟨⟨Z564,Z4442,Z564,Z564⟩,⟨(R u12 Z1425 12),Z5461,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5958,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3052,Z7012,Z3052,Z3052⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4619 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z6180,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,Z7238,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3773,Z7640,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1155,Z5142,Z1155,Z1155⟩,⟨(R u45 Z1873 45),(R (R Z5707 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,Z6746,Z2754,Z2754⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4231,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1341,Z5279,Z1341,Z1341⟩,⟨Z2083,Z5807,Z2083,Z2083⟩,⟨Z2942,Z6875,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4482 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5486 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5996,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7066,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z962,Z4658,Z962,Z962⟩,⟨(R u80 Z1646 80),(R (R Z5583 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2518 113),Z6274,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3527,Z7311,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,Z7360,(R u65 Z32 65)⟩,⟨(R u84 Z1032 84),Z4712,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1753,Z5620,Z1753,Z1753⟩,⟨(R u49 Z2588 49),Z6474,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3878,Z7693,(R u8 Z261 8)⟩,⟨Z1205,Z5176,Z1205,Z1205⟩,⟨Z1960,Z5744,Z1960,Z1960⟩,⟨Z2780,Z6793,Z2780,Z2780⟩⟩,⟨⟨Z504,Z4342,Z504,Z504⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨Z2180,Z5838,Z2180,Z2180⟩,⟨Z2988,Z6920,Z2988,Z2988⟩⟩,⟨⟨(R Z748 u16 16),Z4544,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6057,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3284 64),Z7123,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7513,(R u65 Z66 65)⟩,⟨Z1107,(R (R Z5072 u63 63) u127 127),Z1107,Z1107⟩,⟨(R Z1812 u103 103),(R (R Z5649 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 (R u84 Z2661 84) 116),Z6552,(R u116 (R u84 Z2661 84) 116),(R u116 (R u84 Z2661 84) 116)⟩⟩,⟨⟨(R Z299 u72 72),Z4155,Z7744,(R Z299 u72 72)⟩,⟨Z1242,Z5220,Z1242,Z1242⟩,⟨Z1984,Z5769,Z1984,Z1984⟩,⟨(R (R Z2837 u103 103) u127 127),Z6820,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z550,Z4402,Z550,Z550⟩,⟨Z1408,Z5438,Z1408,Z1408⟩,⟨Z2232,(R (R Z5862 u63 63) u127 127),Z2232,Z2232⟩,⟨Z3029,Z6977,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4590 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),Z5548,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z6122,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3397,Z7176,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,Z7589,(R u65 Z115 65)⟩,⟨Z1139,Z5117,Z1139,Z1139⟩,⟨(R Z1841 u52 52),(R (R Z5692 u63 63) u127 127),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u113 Z2713 113),Z6729,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4194,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1315,Z5253,Z1315,Z1315⟩,⟨(R u8 Z2048 8),(R (R Z5788 u63 63) u127 127),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u116 Z2879 116),Z6845,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R u12 Z573 12),Z4451,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1435 u20 20),Z5466,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5966,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7039,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4627 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),Z5570,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6191,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z7245,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3823,Z7647,(R u84 Z183 84)⟩,⟨Z1167,(R Z5149 u103 103),Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5711,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2760,Z6753,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z440 65),Z4244,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z5284 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z5811,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2962,Z6888,Z2962,Z2962⟩⟩,⟨⟨Z671,Z4502,Z671,Z671⟩,⟨(R u29 Z1476 29),Z5492,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z6014,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3169 64),Z7085,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4666,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6360,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3534,Z7332,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7339,(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R (R Z4691 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5598,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6392,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,Z7656,(R u65 Z221 65)⟩,⟨Z1191,Z5159,Z1191,Z1191⟩,⟨Z1943,Z5722,Z1943,Z1943⟩,⟨Z2769,Z6760,Z2769,Z2769⟩⟩,⟨⟨Z455,(R (R Z4252 u63 63) u127 127),Z455,Z455⟩,⟨Z1355,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1355,Z1355⟩,⟨Z2133,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2133,Z2133⟩,⟨Z2972,Z6893,Z2972,Z2972⟩⟩,⟨⟨Z696,(R (R Z4512 u63 63) u127 127),Z696,Z696⟩,⟨(R u93 Z1485 93),Z5500,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6030,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u128 128),Z7099,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7393,(R u1 Z38 1)⟩,⟨Z1042,Z4722,Z1042,Z1042⟩,⟨Z1761,Z5632,Z1761,Z1761⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6494,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z282,Z3890,Z7703,Z282⟩,⟨(R u8 Z1217 8),Z5185,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1968,(R (R Z5749 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2786,Z6803,Z2786,Z2786⟩⟩,⟨⟨(R Z509 u76 76),Z4360,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1389,Z5420,Z1389,Z1389⟩,⟨(R Z2186 u108 108),(R (R Z5846 u63 63) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2994,Z6947,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z758 80),Z4556,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1501 29),Z5532,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6070,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7132,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7531,(R u65 Z71 65)⟩,⟨Z1117,Z5097,Z1117,Z1117⟩,⟨Z1818,(R (R Z5662 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2667 84) 116),Z6674,(R u116 (R u84 Z2667 84) 116),(R u116 (R u84 Z2667 84) 116)⟩⟩,⟨⟨Z320,Z4166,Z7771,Z320⟩,⟨(R u29 Z1266 29),Z5229,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2002,Z5774,Z2002,Z2002⟩,⟨Z2844,Z6827,Z2844,Z2844⟩⟩,⟨⟨Z557,Z4416,Z557,Z557⟩,⟨Z1413,(R (R Z5453 u63 63) u127 127),Z1413,Z1413⟩,⟨(R Z2238 u108 108),(R (R Z5867 u63 63) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3045,Z6990,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6134,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,Z7207,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7602,(R u65 Z126 65)⟩,⟨Z1145,Z5124,Z1145,Z1145⟩,⟨Z1851,Z5700,Z1851,Z1851⟩,⟨Z2734,Z6737,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z365 8),Z4210,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1327,(R (R Z5267 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2070,Z5798,Z2070,Z2070⟩,⟨(R u49 Z2895 49),Z6853,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4462,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1446,Z5475,Z1446,Z1446⟩,⟨(R u45 Z2300 45),Z5982,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3082,Z7054,Z3082,Z3082⟩⟩,⟨⟨Z929,(R Z4642 u103 103),Z929,Z929⟩,⟨(R u93 Z1593 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6218,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z7257,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z7344,(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1022 84) 116),Z4702,(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨Z1729,Z5605,Z1729,Z1729⟩,⟨(R u113 Z2553 113),Z6430,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7663,(R u65 Z233 65)⟩,⟨Z1197,Z5163,Z1197,Z1197⟩,⟨Z1948,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1948,Z1948⟩,⟨Z2773,Z6768,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z472 12),Z4326,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1359,Z5298,Z1359,Z1359⟩,⟨(R u44 Z2152 44),(R Z5829 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2978,Z6903,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z712 80),(R Z4522 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1489 93),Z5504,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6038,Z2329,Z2329⟩,⟨(R u64 Z3277 64),Z7110,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,Z7493,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R (R Z4730 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1770,(R (R Z5637 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2613 113),Z6520,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z4134,Z7725,Z292⟩,⟨Z1229,(R (R Z5189 u63 63) u127 127),Z1229,Z1229⟩,⟨Z1972,(R Z5753 u103 103),Z1972,Z1972⟩,⟨(R Z2811 u63 63),Z6808,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4367 u63 63) u127 127),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1394,Z5426,Z1394,Z1394⟩,⟨(R u44 Z2197 44),Z5850,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2998,Z6954,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z807 80),Z4574,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1505 29),Z5538,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6102,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,Z7143,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7568,(R u1 Z91 1)⟩,⟨Z1124,Z5106,Z1124,Z1124⟩,⟨(R u44 Z1823 44),(R (R Z5679 u63 63) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u116 Z2671 116),Z6717,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z347 u72 72),Z4180,Z7788,(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2034 8),Z5781,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u64 Z2855 64),Z6834,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4422,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1419 12),Z5458,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5871 u63 63) u127 127),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3049,Z7001,Z3049,Z3049⟩⟩,⟨⟨Z901,Z4615,Z901,Z901⟩,⟨Z1553,(R Z5562 u103 103),Z1553,Z1553⟩,⟨(R u80 Z2470 80),Z6156,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3456,Z7228,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7634,(R u65 Z130 65)⟩,⟨Z1149,Z5135,Z1149,Z1149⟩,⟨(R u116 Z1860 116),(R (R Z5704 u63 63) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2749,Z6743,Z2749,Z2749⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4219,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1333,Z5273,Z1333,Z1333⟩,⟨(R (R Z2080 u72 72) u103 103),Z5803,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2928 113),Z6860,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4468 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1454 84),(R Z5483 u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2309 45),Z5990,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7059,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z954,(R (R (R Z4647 u63 63) u103 103) u127 127),Z954,Z954⟩,⟨(R u80 Z1638 80),(R (R Z5580 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z6247,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,Z7285,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,Z7353,(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1028 84) 116),(R (R Z4707 u63 63) u127 127),(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨Z1749,Z5612,Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z6454,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3875,Z7688,(R u8 Z250 8)⟩,⟨Z1201,Z5173,Z1201,Z1201⟩,⟨Z1953,Z5740,Z1953,Z1953⟩,⟨Z2777,Z6774,Z2777,Z2777⟩⟩,⟨⟨Z495,Z4336,Z495,Z495⟩,⟨Z1369,Z5305,Z1369,Z1369⟩,⟨Z2171,(R Z5835 u103 103),Z2171,Z2171⟩,⟨Z2985,Z6909,Z2985,Z2985⟩⟩,⟨⟨(R Z745 u16 16),Z4538,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6054,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3281 64),Z7118,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7504,(R u65 Z63 65)⟩,⟨Z1095,Z5059,Z1095,Z1095⟩,⟨Z1791,Z5645,Z1791,Z1791⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4150,Z7738,(R Z296 u72 72)⟩,⟨Z1236,Z5212,Z1236,Z1236⟩,⟨Z1976,(R Z5764 u103 103),Z1976,Z1976⟩,⟨(R (R Z2834 u103 103) u127 127),Z6816,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z522 12),Z4388,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1402,Z5433,Z1402,Z1402⟩,⟨Z2209,(R (R Z5856 u63 63) u127 127),Z2209,Z2209⟩,⟨Z3023,Z6972,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4582,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),Z5542,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6114,Z2382,Z2382⟩,⟨Z3392,Z7163,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3679,Z7578,(R u1 Z102 1)⟩,⟨Z1133,Z5112,Z1133,Z1133⟩,⟨Z1831,Z5689,Z1831,Z1831⟩,⟨(R u116 Z2675 116),Z6722,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4186 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1304,Z5245,Z1304,Z1304⟩,⟨(R u8 Z2043 8),(R (R Z5785 u63 63) u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u116 Z2872 116),Z6840,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u12 Z567 12),Z4446,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1426,(R (R Z5463 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5960,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u44 Z3055 44),Z7013,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z908,(R (R Z4620 u63 63) u127 127),Z908,Z908⟩,⟨(R u29 Z1564 29),Z5566,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z6182,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3463,Z7239,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3813,Z7641,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1158,Z5145,Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z5708,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2756,Z6748,Z2756,Z2756⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4238,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1343,Z5280,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5808,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z6876,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4486,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z5998,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7082,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4660,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1649 80),Z5584,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,Z7312,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3591,Z7362,(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1033 84) 116),Z4714,(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨Z1755,(R (R Z5624 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z6476,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3879,Z7695,(R u8 Z262 8)⟩,⟨(R u8 Z1209 8),(R (R Z5177 u63 63) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1962,Z5745,Z1962,Z1962⟩,⟨Z2781,Z6794,Z2781,Z2781⟩⟩,⟨⟨Z505,Z4350,Z505,Z505⟩,⟨Z1380,(R (R Z5309 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2182,Z5840,Z2182,Z2182⟩,⟨Z2989,Z6921,Z2989,Z2989⟩⟩,⟨⟨Z750,Z4546,Z750,Z750⟩,⟨(R u93 Z1497 93),(R Z5524 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6058,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z7124,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7514,(R u65 Z67 65)⟩,⟨Z1108,Z5088,Z1108,Z1108⟩,⟨(R Z1813 u103 103),(R (R Z5651 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2662 116),Z6554,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z300,Z4156,Z7745,Z300⟩,⟨(R u84 Z1245 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1987,Z5770,Z1987,Z1987⟩,⟨(R (R Z2838 u103 103) u127 127),Z6821,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z551,Z4403,Z551,Z551⟩,⟨Z1409,Z5441,Z1409,Z1409⟩,⟨Z2234,Z5863,Z2234,Z2234⟩,⟨Z3033,Z6979,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5549,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6123,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3399,Z7177,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,Z7592,(R u65 Z116 65)⟩,⟨Z1140,Z5118,Z1140,Z1140⟩,⟨Z1845,Z5693,Z1845,Z1845⟩,⟨(R u113 Z2714 113),Z6731,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4196,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1316,Z5254,Z1316,Z1316⟩,⟨(R u8 Z2049 8),(R Z5791 u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2882,Z6846,Z2882,Z2882⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4454,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1440,Z5469,Z1440,Z1440⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5968,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u64 Z3065 64),Z7041,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4634 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6192,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z7248,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3830,Z7648,(R (R Z189 u72 72) u76 76)⟩,⟨Z1169,Z5150,Z1169,Z1169⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨Z2762,Z6754,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z4246,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R Z5286 u103 103),Z1350,Z1350⟩,⟨(R u109 Z2116 109),(R (R Z5813 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z6889,Z2965,Z2965⟩⟩,⟨⟨(R Z692 u16 16),Z4504,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,Z7086,Z3183,Z3183⟩⟩,⟨⟨Z979,Z4667,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5591,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6362,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3536,Z7333,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33209 ok33209)
