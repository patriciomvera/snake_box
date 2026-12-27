import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s28868 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277107) (lf 155653) (lf 155653)) (node (lf 130304812884133) (lf 16912449552) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 1130538757541249062) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241477) (lf 9076536757075279380502) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004103) (lf 3285391) (lf 13490004103) (lf 13490004103)) (node (lf 101716973625493) (lf 139649520484396) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159878) (lf 1130534363923857512) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104127639725) (lf 9076843009546522525732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 1080971123422527516) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 7896125292435443646508) (lf 417835) (lf 417835)) (node (lf 119311441748167) (lf 9002947931467330224136) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 8560262128882793775160) (lf 16577880275) (lf 16577880275))) (node (node (lf 125906229502117) (lf 963877534721294388) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 1130504670667014152) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843421) (lf 7969732108252646506510) (lf 1843421) (lf 1843421)) (lf 14020088513050675347548))) (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 131404458762415) (lf 1008911876090232848) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443769480) (lf 1441819) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 107762206408726) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855654) (lf 123157382692916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192721) (lf 5534689829625983565832) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298226494919463764140) (lf 891813893100847160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5973155863) (lf 12886237248) (lf 5973155863) (lf 5973155863)) (node (lf 2056347) (lf 7084369478396991160372) (lf 2056347) (lf 2056347)) (node (lf 9076798002144061571222) (lf 7231799293808627335180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 114362363281476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416508069) (lf 918839888039215168) (lf 12416508069) (lf 12416508069)) (node (lf 15369609413) (lf 1130504670935449612) (lf 15369609413) (lf 15369609413)) (node (lf 17114603743) (lf 135249460641806) (lf 17114603743) (lf 17114603743)) (lf 140204310388927))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (node (lf 12953460911) (lf 109961632350236) (lf 12953460911) (lf 12953460911)) (node (lf 100344827885064449117683724) (lf 1130512371275055172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960349040712) (lf 7305658340891777351716) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 548880) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 139650862661696) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 8560027915313891016712) (lf 16309215443) (lf 16309215443)) (node (lf 17114718443) (lf 1062963873080770640) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164998020038606860) (lf 16107462768) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 9298059833138968330294) (lf 12685058221) (lf 12685058221)) (node (lf 123159866687688) (lf 972874285931233292) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323415) (lf 118760544075846) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15637881009) (lf 1008918479804039244) (lf 15637881009) (lf 15637881009)) (node (lf 44535120453701) (lf 96767426330644) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101272273) (lf 936845489449074708) (lf 15101272273) (lf 15101272273)) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 7527091322972686172188) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 1130537660177088582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 9002839860469435924516) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 131954482479120) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 131956428636256) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269854691524) (lf 8560117987306438590472) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507192107185) (lf 8560172056890246201400) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368227) (lf 1008900885470511148) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 9298122895628379537484) (lf 12819292335) (lf 12819292335)) (node (lf 1827027) (lf 8707836057283482812428) (lf 1827027) (lf 1827027)) (node (lf 7852597337) (lf 134154378182736) (lf 7852597337) (lf 7852597337))) (node (node (lf 15772016811) (lf 1144046259834699888) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 1130531059885998102) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990851) (lf 8707800032884510294036) (lf 1990851) (lf 1990851)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 918828887084204048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 101166881923128) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 828759098526203926) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 109962840309806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065127054) (lf 16846225512) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057823917) (lf 936845490657034278) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145171) (lf 11544059948) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 9371864818334892130348) (lf 1548467) (lf 1548467)) (node (lf 122610110881943) (lf 118756383326216) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157))) (node (node (lf 10847144912193109418018) (lf 1144021519816441908) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 680003) (lf 1130512367248523272) (lf 680003) (lf 680003)) (node (lf 1810637) (lf 828759097989333006) (lf 1810637) (lf 1810637)) (lf 114852565098911132447113276))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 105015105872015) (lf 1080973869248479248) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679563) (lf 1130512370469748792) (lf 1679563) (lf 1679563)) (node (lf 15638257831) (lf 8560226081394077073430) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948557) (lf 7674512142180183867400) (lf 16174948557) (lf 16174948557)) (node (lf 62129856897071) (lf 1062950678941237304) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5973155849) (lf 13422362691) (lf 5973155849) (lf 5973155849)) (node (lf 4362575901) (lf 7527136372163099492404) (lf 4362575901) (lf 4362575901)) (node (lf 6510288983) (lf 6125057699778824273932) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 8707908145663846449220) (lf 2023543) (lf 2023543))) (node (node (lf 11879637129) (lf 1135012670153392192) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504451858498) (lf 1130517865075179532) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843297) (lf 8559964871516177481748) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 131951865233436) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871749) (lf 1130522266879852612) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 828759099465728036) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745222791) (lf 98966985670672) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 131954818023496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449555) (lf 7305658325498614562824) (lf 16443449555) (lf 16443449555)) (node (lf 17114718383) (lf 13960085584) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832345229) (lf 16912449603) (lf 14832345229) (lf 14832345229)) (node (lf 16980091053) (lf 9371864823832450269238) (lf 16980091053) (lf 16980091053)) (node (lf 1007709) (lf 7231952416195958210572) (lf 1007709) (lf 1007709)) (node (lf 1144050111280365782) (lf 134153707094086) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1044936280432230564) (lf 1135019267223158860) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 48933703852103) (lf 1130512368053829652) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 7674674278363839266836) (lf 1892581) (lf 1892581)) (lf 3162383))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 8855355975473992138780) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027415695) (lf 1044949473161969744) (lf 14027415695) (lf 14027415695)) (node (lf 68727060930661) (lf 7969876235535350530084) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 139654083887216) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269451923604) (lf 7969876220142187741192) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507057856689) (lf 7674737348549831868472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 29140078338053) (lf 1135001675037114412) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 9372026965513663807564) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 9003074034455920082956) (lf 1728715) (lf 1728715)) (node (lf 1693418338862825528) (lf 129756868477016) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 11068316684945203691532) (lf 1134992876326060048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135164195684672269221896) (lf 16845553686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 8707908119275567382548) (lf 1876069) (lf 1876069)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 918829986595848208) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 114361021718608) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 11812388886) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 131953073193006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 1130538762775740532) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 101166210285606) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117659959222418) (lf 13087653934) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564851) (lf 8264961095818015064110) (lf 1564851) (lf 1564851)) (node (lf 135804116164807) (lf 127552476479496) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566517) (lf 135252279214136) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282355879) (lf 963877534855512118) (lf 12282355879) (lf 12282355879)) (node (lf 1728707) (lf 1044920334828765192) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 101164599672846) (lf 14832738461) (lf 14832738461)) (lf 1139548160517701820))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 1144026463994478608) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663115) (lf 1130531062167699512) (lf 1663115) (lf 1663115)) (node (lf 16577781959) (lf 118757322850326) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091735) (lf 131953610063926) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556937) (lf 6124994647185017716744) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666995246) (lf 936856486444400708) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1261056277933621256) (lf 13691805772) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8389107765) (lf 8265060178308352278580) (lf 8389107765) (lf 8389107765)) (node (lf 6510288969) (lf 7305649320498383061004) (lf 6510288969) (lf 6510288969)) (node (lf 8523800663) (lf 134153572876356) (lf 8523800663) (lf 8523800663))) (node (node (lf 15637733513) (lf 918844288233209928) (lf 15637733513) (lf 15637733513)) (node (lf 12027736550504384708614) (lf 10403020812) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1585320401457348688) (lf 7231862348601457147924) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326211))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 6641602571436743295004) (lf 1466419) (lf 1466419)) (node (lf 130306960662733) (lf 1130537660042870852) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976939) (lf 1044931881579905060) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 105557613084688) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443482329) (lf 882802293115224072) (lf 16443482329) (lf 16443482329)) (node (lf 62129856946257) (lf 14496956504) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1835164) (lf 17047249022) (lf 1835164) (lf 1835164)) (node (lf 4362592303) (lf 7896125303430559924288) (lf 4362592303) (lf 4362592303)) (node (lf 778267) (lf 101164465455116) (lf 778267) (lf 778267)) (node (lf 1144050110474928310) (lf 9002983999846767853648) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1044936280432214152) (lf 1080981571400237142) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933166964745) (lf 1130538756333289492) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 7305793440084505690132) (lf 1876131) (lf 1876131)) (lf 3424537))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 98967589650476) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040845521) (lf 16846028880) (lf 16040845521) (lf 16040845521)) (node (lf 62129722466349) (lf 8560181053094384680996) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3557007381) (lf 783715955829489692) (lf 3557007381) (lf 3557007381)) (node (lf 105565532897460) (lf 9297942734051098345516) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106488855) (lf 7674737322161552801800) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 108863999754296) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10773348927598900822020) (lf 878307492130979886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 175926223028284) (lf 698136016694919176) (lf 175926223028284) (lf 175926223028284)) (node (lf 9224371956932425629850) (lf 792714907807285262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 8781713156148537688168) (lf 1024123) (lf 1024123))) (node (node (lf 90673421238057828838834188) (lf 12080021520) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614661) (lf 16845668388) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 134150351650836) (lf 7047258149) (lf 7047258149)) (lf 3260711)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 11142328842320922066958) (lf 900819985864507408) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262142083443769540) (lf 138004548419692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 7969822184643240591382) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740152582155) (lf 3539321) (lf 24740152582155) (lf 24740152582155)) (node (lf 65424767508519) (lf 105565196386356) (lf 65424767508519) (lf 65424767508519)) (node (lf 62127843418129) (lf 792710509358055432) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167116) (lf 118758396592166) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825393685) (lf 13087703092) (lf 3825393685) (lf 3825393685)) (node (lf 1466539) (lf 9371846805035894243374) (lf 1466539) (lf 1466539)) (node (lf 135804653068439) (lf 135249057988616) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549875) (lf 108864805060676) (lf 16980549875) (lf 16980549875))) (node (node (lf 100617059360903) (lf 1144021519950659638) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512599404548) (lf 1130538755527983112) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8523620447) (lf 118756785979406) (lf 8523620447) (lf 8523620447)) (lf 14093884496544902529086))) (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1130538758749208632) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 134150485868566) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 89620666875920) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669463) (lf 112163071557696) (lf 135802102669463) (lf 135802102669463)) (node (lf 1080987069898653896) (lf 7674521149379438624776) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192058031) (lf 972886382975057990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 15033720928) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 7379562420672666271798) (lf 12953559221) (lf 12953559221)) (node (lf 15101272279) (lf 90169349013516) (lf 15101272279) (lf 15101272279)) (node (lf 69826975031351) (lf 8707800060372300988486) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12416491657) (lf 1080973874818842696) (lf 12416491657) (lf 12416491657)) (node (lf 14430036103) (lf 16845488142) (lf 14430036103) (lf 14430036103)) (node (lf 15101321425) (lf 8560036929110215540756) (lf 15101321425) (lf 15101321425)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 12282405043) (lf 8855211860285916020764) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 1130522267014070342) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 7305739405685070168100) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250834952) (lf 117660831105040) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3825655861) (lf 123159664394326) (lf 3825655861) (lf 3825655861)) (node (lf 16443449493) (lf 7231952413996934955016) (lf 16443449493) (lf 16443449493)) (node (lf 1657386792662171728) (lf 15973351534) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 303139) (lf 864785697394393132) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 8855401035659521736776) (lf 8523341871) (lf 8523341871)) (node (lf 1810643) (lf 8560226075896518934540) (lf 1810643) (lf 1810643)) (node (lf 7986913337) (lf 127557308317776) (lf 7986913337) (lf 7986913337))) (node (node (lf 11745468587) (lf 1080987068958376032) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 138000521674774) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 7674737328758622568468) (lf 1892515) (lf 1892515)) (lf 3440925))) (node (node (node (lf 1122313) (lf 3359083) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040681615) (lf 1130538760896692312) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091627) (lf 8560262117887677497380) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626117) (lf 900805692213452828) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 8855247897879028072492) (lf 499739) (lf 499739)) (node (lf 103366625961301253300994070) (lf 108860778528776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085497268139327664) (lf 8781587028970692018232) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12148056197) (lf 900818892459933748) (lf 12148056197) (lf 12148056197)) (node (lf 12953575601) (lf 1130493675550572552) (lf 12953575601) (lf 12953575601)) (node (lf 6510321693) (lf 792723703900438542) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 135255500439656) (lf 2089211) (lf 2089211))) (node (node (lf 130303739125901) (lf 13690830864) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013063) (lf 1130512369261789222) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564517) (lf 6789140491931134230550) (lf 7852564517) (lf 7852564517)) (lf 3391789))))) (node (node (node (node (node (lf 155659) (lf 3375413) (lf 155659) (lf 155659)) (node (lf 130303739076749) (lf 17046683664) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 11141341222) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 90170020102166) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004101) (lf 3342703) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 98967723868206) (lf 134702591025317) (lf 134702591025317)) (node (lf 999913480043151502) (lf 1130537662458789992) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 130307900154029) (lf 129753378816036) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838659603) (lf 1134996726765027356) (lf 5838659603) (lf 5838659603)) (node (lf 417819) (lf 8265060173910305767468) (lf 417819) (lf 417819)) (node (lf 135804250415315) (lf 114358336749576) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 8707836081472738623544) (lf 16577880243) (lf 16577880243))) (node (node (lf 8412526040113556504708) (lf 1008913530995081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 882790748243132424) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 8560027918612425900046) (lf 15101305037) (lf 15101305037)) (lf 14020088513050675347516))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 918844280247222288) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 1441947) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 7674737329858134196246) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396644407632368042000) (lf 792714907404632072) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298240007367613317292) (lf 936849889374634040) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825377289) (lf 12885450816) (lf 3825377289) (lf 3825377289)) (node (lf 9224227824150015983770) (lf 7527091336166825705524) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798001593970114710) (lf 7305586270103599759372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 8560262135479863541828) (lf 16980549813) (lf 16980549813))) (node (node (lf 11208532105) (lf 918841539252813888) (lf 11208532105) (lf 11208532105)) (node (lf 15369543813) (lf 882790748511567884) (lf 15369543813) (lf 15369543813)) (node (lf 1827031) (lf 6789077440436839301140) (lf 1827031) (lf 1827031)) (lf 1148555360443678942))) (node (node (node (lf 11074117765) (lf 3440973) (lf 11074117765) (lf 11074117765)) (node (lf 16174686383) (lf 112160655638556) (lf 16174686383) (lf 16174686383)) (node (lf 100344827939109294114947084) (lf 936856485035114564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 7969741127546529169444) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25839664226311) (lf 1597456) (lf 25839664226311) (lf 25839664226311)) (node (lf 135802505322647) (lf 112163608428616) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134419) (lf 90169080578056) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 1071971072335528016) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312397) (lf 16107044931) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 9371846809433940754486) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 1098975075497836556) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 9003056051943247773766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15637815433) (lf 1080976071694614604) (lf 15637815433) (lf 15637815433)) (node (lf 48933166964805) (lf 138000521658388) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013431976714764496) (lf 972874286468104212) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 7896026204447548293148) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 1130538759688732742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930667) (lf 9076626836764408348708) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013723795) (lf 138551552344080) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 138553498501216) (lf 4362543157) (lf 4362543157)) (node (lf 990910679371776148) (lf 101164197019656) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507192074449) (lf 8707746009480191049784) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1400995) (lf 1008913530458210348) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 8855446073854818779212) (lf 17114325175) (lf 17114325175)) (node (lf 1827019) (lf 9002983962463372509196) (lf 1827019) (lf 1827019)) (node (lf 7852597305) (lf 135253889826896) (lf 7852597305) (lf 7852597305))) (node (node (lf 8633859947400709554314) (lf 1144052856904466556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 1130537656955863062) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990819) (lf 114359142055956) (lf 1990819) (lf 1990819)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 1080958476085461008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906181) (lf 138001058758712) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 936845489583292438) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 112161863598126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978770662473870) (lf 15838961772) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091597) (lf 1107982276497424422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782145159) (lf 11543273516) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 8855446056262632734764) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 8707908112678497615880) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566579) (lf 129754720993336) (lf 8389566579) (lf 8389566579))) (node (node (lf 10847144907794593103878) (lf 864791194952532022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1614019) (lf 936833943771676680) (lf 1614019) (lf 1614019)) (node (lf 2072797) (lf 936845489046421518) (lf 2072797) (lf 2072797)) (lf 1139548161054703836))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 131404458746023) (lf 1144024264971190288) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 936849887965347896) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 8707800033984021921814) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206729) (lf 7969660047360073564168) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574767) (lf 1098979475960266808) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056275651919880) (lf 13423370312) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389140541) (lf 8265006135112823734324) (lf 8389140541) (lf 8389140541)) (node (lf 5973401673) (lf 792723703766220812) (lf 5973401673) (lf 5973401673)) (node (lf 8523800691) (lf 127556503011396) (lf 8523800691) (lf 8523800691))) (node (node (lf 15637815463) (lf 1135014321366990912) (lf 15637815463) (lf 15637815463)) (node (lf 12027664485213765386246) (lf 1044912086343442444) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600517712) (lf 82473304375316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 138548935098396) (lf 132504104607917) (lf 132504104607917)) (node (lf 112713566560397) (lf 1044942876092203076) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 882802294994272292) (lf 15638241481) (lf 15638241481))) (node (node (lf 95667109314694) (lf 107214463729680) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 138551887888456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564352149) (lf 8560036922513145774088) (lf 14564352149) (lf 14564352149)) (node (lf 9372026984762366017710) (lf 1044953872617767000) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414155484147122316) (lf 16913031292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 8855401025763917086774) (lf 16980091037) (lf 16980091037)) (node (lf 761883) (lf 7674674273965792755724) (lf 761883) (lf 761883)) (node (lf 1144050111280365750) (lf 135253218738246) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1044931881714614408) (lf 1135019269370642508) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874311) (lf 1130522263658627092) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 7969822183543728963604) (lf 1925349) (lf 1925349)) (lf 3457297))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 9298077833243826683932) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966988999) (lf 1130531063778312272) (lf 14966988999) (lf 14966988999)) (node (lf 62129722662989) (lf 8560172045895129923620) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 139654889193596) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854576788) (lf 8560172030501967134728) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507057660081) (lf 7969885253729721565240) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 55528894341157) (lf 1135014320024813612) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 8855446079352376918102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 129751768203276) (lf 2056403) (lf 2056403)) (node (lf 1693418338862694456) (lf 130856380121176) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 11068532865973856059428) (lf 1144000075715018768) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754491495030974873608) (lf 138000521789476) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315726437) (lf 9003056024455457079316) (lf 7315726437) (lf 7315726437)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 61026049810471) (lf 1135002771930857488) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 138002669371472) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 7231952421693516349462) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 138550143057966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535388905489) (lf 16375832692) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590573) (lf 107763280150566) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870385950048390) (lf 12080021539) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 9371765740242601426990) (lf 1564843) (lf 1564843)) (node (lf 118211661586583) (lf 129751499767816) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 7674737355146901635140) (lf 7852564533) (lf 7852564533))) (node (node (lf 11745419399) (lf 1080963977066709046) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 1130531058946473992) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 108861181181966) (lf 16980353181) (lf 16980353181)) (lf 9335178535360133824700))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 8781442908838841073806) (lf 1135039055815114768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 1130533261190987832) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 127553416003606) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505339063) (lf 138550679928886) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178579145) (lf 792716006916276232) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194347) (lf 972885283463430212) (lf 16175194347) (lf 16175194347))) (node (node (lf 237595) (lf 14362632278) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 8855355988668131672116) (lf 4094009373) (lf 4094009373)) (node (lf 6510288969) (lf 7969732107153134878732) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 135253084520516) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416589989) (lf 963880282359513160) (lf 12416589989) (lf 12416589989)) (node (lf 14430052551) (lf 16845471756) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457315920) (lf 7305649324896429572116) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 7379472334386467536924) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 1130538759554515012) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261412394) (lf 1098975077108449316) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44531361882121) (lf 109964249595920) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 131955086458956) (lf 1515577) (lf 1515577)) (node (lf 14832836757) (lf 936845488643768328) (lf 14832836757) (lf 14832836757)) (node (lf 62129856913489) (lf 1108013063494090856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15033958556) (lf 783720904101576748) (lf 15033958556) (lf 15033958556)) (node (lf 8523358271) (lf 8855355999663247949896) (lf 8523358271) (lf 8523358271)) (node (lf 680011) (lf 107761535320076) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 118761215164496) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1400875) (lf 1135024764781297750) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 10403086356) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 8560172037099036901396) (lf 1925351) (lf 1925351)) (lf 3490073))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 100067101294636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730767) (lf 1044953871208480856) (lf 16040730767) (lf 16040730767)) (node (lf 68726792429613) (lf 9002902910864219226148) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339626131) (lf 819744752848519196) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 9371729710346070769708) (lf 516157) (lf 516157)) (node (lf 65426915254295) (lf 7969885227341442498568) (lf 65426915254295) (lf 65426915254295)) (node (lf 8892402629997261095088) (lf 7969930289725995352120) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12148121765) (lf 1080959579020197934) (lf 12148121765) (lf 12148121765)) (node (lf 175926223028280) (lf 698139315229851656) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810525) (lf 6051207674188580175886) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 9003074085033454960744) (lf 1040507) (lf 1040507))) (node (node (lf 11068532865973856010252) (lf 12214255632) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125765) (lf 138000521805862) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693637) (lf 135249863294996) (lf 7315693637) (lf 7315693637)) (lf 3309863)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 918834384642424848) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7969930299079227113608) (lf 138004682637422) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 8560117995003019984918) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740152582149) (lf 3187075) (lf 24740152582149) (lf 24740152582149)) (node (lf 65424767508503) (lf 109963242962996) (lf 65424767508503) (lf 65424767508503)) (node (lf 62128917192777) (lf 7674476113383164837896) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167084) (lf 8707908129171172032550) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5972877333) (lf 12215148598) (lf 5972877333) (lf 5972877333)) (node (lf 2056371) (lf 9371954891426951331886) (lf 2056371) (lf 2056371)) (node (lf 135804116066455) (lf 792711609138135052) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 7969930296323065118788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 127005875364007) (lf 900825489529700416) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758963909) (lf 10402988040) (lf 13758963909) (lf 13758963909)) (node (lf 8523604055) (lf 8707908115977032499214) (lf 8523604055) (lf 8523604055)) (lf 14093884496544902398014))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 95667980976156) (lf 11879702701) (lf 11879702701)) (node (lf 59928551661581) (lf 12349300792) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161895) (lf 135249997512726) (lf 7584161895) (lf 7584161895))) (node (node (lf 918828892453707914) (lf 85766403489808) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 100617327796375) (lf 117660629778496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761491) (lf 7969669054559328321544) (lf 1761491) (lf 1761491)) (node (lf 17114734831) (lf 13288996934) (lf 17114734831) (lf 17114734831))) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 7527136373262611120182) (lf 12953559213) (lf 12953559213)) (node (lf 14564384969) (lf 6789149493632830849036) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421719) (lf 9002947965552190685254) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15637880997) (lf 1135017070347386952) (lf 15637880997) (lf 15637880997)) (node (lf 15503777927) (lf 1130485979774369812) (lf 15503777927) (lf 15503777927)) (node (lf 123709890961617) (lf 828759098391986196) (lf 123709890961617) (lf 123709890961617)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 9371720694350722990108) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 1044943975603830854) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 7969822192339821985828) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 123156241842192) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 131955757547606) (lf 4362543159) (lf 4362543159)) (node (lf 16443482309) (lf 7305739390291907379208) (lf 16443482309) (lf 16443482309)) (node (lf 1657386792662138960) (lf 16376004724) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 319523) (lf 900827139401121836) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 9371909869724328706120) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 8707800028486463782924) (lf 1810635) (lf 1810635)) (node (lf 7986815065) (lf 8781713142954398154832) (lf 7986815065) (lf 7986815065))) (node (node (lf 11611234443) (lf 1135030264486920288) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 1130504671606538262) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 8560181044298291658772) (lf 1990891) (lf 1990891)) (lf 3473693))) (node (node (node (lf 1140924423) (lf 3178861) (lf 1140924423) (lf 1140924423)) (node (lf 134702591025331) (lf 123156845821996) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040845511) (lf 14496784472) (lf 16040845511) (lf 16040845511)) (node (lf 132507057873101) (lf 8707836070477622345764) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10537312389) (lf 900827138327379996) (lf 10537312389) (lf 10537312389)) (node (lf 516147) (lf 9297969755648862617644) (lf 516147) (lf 516147)) (node (lf 103367511432038939215151126) (lf 7969930263337716285448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 9002947957855609290808) (lf 16577896691) (lf 16577896691))) (node (node (lf 15369412773) (lf 900827139937992756) (lf 15369412773) (lf 15369412773)) (node (lf 12953559225) (lf 1130494775062216712) (lf 12953559225) (lf 12953559225)) (node (lf 8389369933) (lf 6789140487533087719438) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 130857722298476) (lf 2056435) (lf 2056435))) (node (node (lf 97318390243469) (lf 14362001424) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 1130522264866586662) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 7305649325995941199894) (lf 6778560549) (lf 6778560549)) (lf 3457325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 783720896249823248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013061) (lf 16845684774) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443613413) (lf 792724803948953622) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960357789828) (lf 3375473) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025301) (lf 100067235512366) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071971074081079438) (lf 1130538761970434152) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104396091621) (lf 134151425392676) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691175943) (lf 1135014318951071772) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558540946620442) (lf 8855355984270085161004) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441748119) (lf 8560262102494514708488) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 9076770962947600744504) (lf 16309182643) (lf 16309182643))) (node (node (lf 1368103) (lf 1080962877555081268) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 1130511267736879112) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 9002749776382260445198) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675216444))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 963880277192015888) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 2056368) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 8560181045397803286550) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104703966975552176150) (lf 138550545711156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432137) (lf 6789068426640514777096) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 972878686393663544) (lf 1957999) (lf 1957999))) (node (node (lf 5972860937) (lf 13087801408) (lf 5972860937) (lf 5972860937)) (node (lf 4362575925) (lf 7896026217641687826484) (lf 4362575925) (lf 4362575925)) (node (lf 1777753) (lf 7674521151578461880332) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 8707836088069808390212) (lf 16443547829) (lf 16443547829))) (node (node (lf 15637733541) (lf 1080969474624847936) (lf 15637733541) (lf 15637733541)) (node (lf 8412634141899923931268) (lf 1130511268005314572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 7674521155976508391444) (lf 17114587351) (lf 17114587351)) (lf 1148555360443547838))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607919) (lf 117658213859356) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114897932) (lf 1130517868833275972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 8560036937906308562980) (lf 16175145191) (lf 16175145191))) (node (node (lf 1215980696489771014) (lf 94568939094032) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 135801968320663) (lf 117661166649416) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 792724803009429512) (lf 16309182611) (lf 16309182611)) (node (lf 17114718439) (lf 1098992670099800144) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684861589) (lf 16107724912) (lf 12684861589) (lf 12684861589)) (node (lf 16980091061) (lf 8855355989767643299894) (lf 16980091061) (lf 16980091061)) (node (lf 761939) (lf 1107982274752593932) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 127556637229126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15637880969) (lf 1080976068271767619) (lf 15637880969) (lf 15637880969)) (node (lf 57729259987013) (lf 1130504671472320532) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 1044931880506163220) (lf 876645) (lf 876645)) (lf 3326217))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 7527136358968959959068) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415751) (lf 13288824902) (lf 14027415751) (lf 14027415751)) (node (lf 62129722712141) (lf 101166076067876) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161207443) (lf 139651063988240) (lf 14161207443) (lf 14161207443)) (node (lf 466997) (lf 139653010145376) (lf 466997) (lf 466997)) (node (lf 1098999269854691476) (lf 7305793433487435923464) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507192074417) (lf 9076680890955053170744) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1466531) (lf 1080958479508570156) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 9298167931624653324364) (lf 17114325167) (lf 17114325167)) (node (lf 2056415) (lf 118756651761676) (lf 2056415) (lf 2056415)) (node (lf 7852466233) (lf 8707908156658962727000) (lf 7852466233) (lf 7852466233))) (node (node (lf 1417261) (lf 10469212176) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1130538756467507222) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 8560262109091584475156) (lf 1597603) (lf 1597603)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1135001672419213328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 138001864065092) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 972874286602321942) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3178869) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 117659421818926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 16846258284) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 11812519974) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100065692762246) (lf 13087637548) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548443) (lf 9298167914032467279916) (lf 1548443) (lf 1548443)) (node (lf 119311441649815) (lf 9003056017858387312648) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679221) (lf 130854232637496) (lf 7852679221) (lf 7852679221))) (node (node (lf 10847144912192639614982) (lf 900827140072210486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 972862740790706184) (lf 1630403) (lf 1630403)) (node (lf 1810589) (lf 972874286065451022) (lf 1810589) (lf 1810589)) (lf 1139548161054703804))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 1080976068271767568) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 1130517868027969592) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 114359276273686) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669491) (lf 117659958689846) (lf 135802102669491) (lf 135802102669491)) (node (lf 16174948553) (lf 8559955857719852957704) (lf 16174948553) (lf 16174948553)) (node (lf 69826438324271) (lf 1107986675215024184) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1261056277933637652) (lf 13691543628) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094074925) (lf 8265042163909842763828) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 6789140486433576091660) (lf 5973401673) (lf 5973401673)) (node (lf 7986896983) (lf 129755526299716) (lf 7986896983) (lf 7986896983))) (node (node (lf 12416508041) (lf 1144019869408149568) (lf 12416508041) (lf 12416508041)) (node (lf 12027736542807803314182) (lf 1130531059214909452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600517712) (lf 6125057704176870785044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 16174817457) (lf 139648446742556) (lf 16174817457) (lf 16174817457)) (node (lf 130306155323589) (lf 1130531062973005892) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145161) (lf 891809494249029668) (lf 16175145161) (lf 16175145161))) (node (node (lf 9346855575561) (lf 100060054863888) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 139651399532616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443400389) (lf 91268592222216) (lf 16443400389) (lf 16443400389)) (node (lf 1974385) (lf 1062968271127281752) (lf 1974385) (lf 1974385))) (node (node (lf 15101075613) (lf 17046986878) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 9371909859828724056118) (lf 1564735) (lf 1564735)) (node (lf 778323) (lf 8707691942095406694412) (lf 778323) (lf 778323)) (node (lf 1144050111280234678) (lf 8560262142076933308496) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1044936279761125512) (lf 1144026468625399884) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453641) (lf 1130531059751780372) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 8560117993903508357140) (lf 1990885) (lf 1990885)) (lf 3522833))) (node (node (node (lf 11208351879) (lf 3260771) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 9371864809538799108124) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730823) (lf 1130533262801600592) (lf 16040730823) (lf 16040730823)) (node (lf 68727060930637) (lf 107763145932836) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1946329107) (lf 774708756574732316) (lf 1946329107) (lf 1946329107)) (node (lf 12953526455) (lf 6641611587432091074604) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 8707745983091911983112) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 8560181064089500958776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10773348927599370608674) (lf 878300895061114926) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047702584) (lf 9298240000213807661152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056395) (lf 135249326424076) (lf 2056395) (lf 2056395)) (node (lf 1693418338057388088) (lf 134154915053656) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 11068532857727317475340) (lf 11543085072) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99135754527527676485877768) (lf 1130504672546062372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 127553281785876) (lf 7852597349) (lf 7852597349)) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 1144009971319816208) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 138003206242392) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 7305739397988488773654) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 139649654702126) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 16846323828) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 8707800042780114944038) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117659959222406) (lf 12080930868) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564827) (lf 7527172397661583638574) (lf 1564827) (lf 1564827)) (node (lf 135804116164759) (lf 130851011411976) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300533) (lf 7969885260326791331908) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15503581351) (lf 1080963973643788342) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 1130533257969762312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 8707800029585975410702) (lf 1826911) (lf 1826911)) (lf 2089087))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651726) (lf 1144046255204073488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 1130534360702631992) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 129752439291926) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 3506559) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353741) (lf 6789077433839769534472) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 13154779204) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286299) (lf 14362001475) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 9298077846437966217268) (lf 8389107757) (lf 8389107757)) (node (lf 794713) (lf 8560027917512914272268) (lf 794713) (lf 794713)) (node (lf 7986667575) (lf 7969930297422576746566) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879620745) (lf 963880284506996808) (lf 11879620745) (lf 11879620745)) (node (lf 15503794375) (lf 936833944174329870) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401323098192) (lf 7969732111551181389844) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 7717969971) (lf 7527046286976412385308) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629957) (lf 13154607172) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 11812503588) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851340) (lf 112155286855696) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558581) (lf 138552156323916) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443449541) (lf 972874285662797832) (lf 16443449541) (lf 16443449541)) (node (lf 62129722695761) (lf 15570698344) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1835200) (lf 810742501865848876) (lf 1835200) (lf 1835200)) (node (lf 4228309039) (lf 9298077857433082495048) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608356753915930) (lf 7674737324360576057356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986913385) (lf 8707908152260916215888) (lf 7986913385) (lf 7986913385))) (node (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 16845537300) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990887) (lf 9002893894868871446548) (lf 1990887) (lf 1990887)) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 109962706092076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040681671) (lf 1130531064315183192) (lf 16040681671) (lf 16040681671)) (node (lf 68726792233005) (lf 108862657576996) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 10537312403) (lf 10537312403)) (node (lf 499763) (lf 7527082324569524437036) (lf 499763) (lf 499763)) (node (lf 65426780905495) (lf 8560181037701221892104) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919390896) (lf 8560226100085774745656) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11611185285) (lf 1135002774548742190) (lf 11611185285) (lf 11611185285)) (node (lf 175926223011896) (lf 1130484879457419272) (lf 175926223011896) (lf 175926223011896)) (node (lf 6510321741) (lf 82472901722126) (lf 6510321741) (lf 6510321741)) (node (lf 1007723) (lf 129757942218856) (lf 1007723) (lf 1007723))) (node (node (lf 95119232770189) (lf 12885426192) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 1130504672680280102) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 6125057705276382412822) (lf 7315693605) (lf 7315693605)) (lf 3326247)))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 131403519221927) (lf 1135007169977434128) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 138005085290612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798663) (lf 9076626829067826954262) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 112162266251316) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750363153) (lf 792711608869699592) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855504637150434525356) (lf 129753513033766) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825393673) (lf 12214362166) (lf 3825393673) (lf 3825393673)) (node (lf 1400987) (lf 9298239972726016966702) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061571270) (lf 792714907673067532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662517) (lf 8560226106682844512324) (lf 16443662517) (lf 16443662517))) (node (node (lf 8486322024707295297670) (lf 900825483422752832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 16845438984) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321431) (lf 129751902421006) (lf 15101321431) (lf 15101321431)) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783085) (lf 98966515908636) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 16845832248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161893) (lf 6789149506826970382372) (lf 7584161893) (lf 7584161893))) (node (node (lf 7527046286980775231620) (lf 107212852920336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968418983) (lf 131954281152576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 8559964864919107715080) (lf 1990867) (lf 1990867)) (node (lf 140203907735727) (lf 972891880533196880) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10478020865789331144716) (lf 15033983072) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 7527172402059630149686) (lf 12953559197) (lf 12953559197)) (node (lf 123709622509769) (lf 828759097855115276) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421687) (lf 114362497499206) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637717129) (lf 1144024269602144328) (lf 15637717129) (lf 15637717129)) (node (lf 8486466154191170060422) (lf 1130493676355878932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101305049) (lf 882802293920530452) (lf 15101305049) (lf 15101305049)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 7527055294175667142684) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 1130531063107223622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 8560118002699601379364) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 123158389325840) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 138552827412566) (lf 4362543159) (lf 4362543159)) (node (lf 14832672917) (lf 7674674271766769500168) (lf 14832672917) (lf 14832672917)) (node (lf 1657386792527921232) (lf 16510222454) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 417827) (lf 918828892922937388) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 9372081006510169096264) (lf 12953575599) (lf 12953575599)) (node (lf 2056413) (lf 114358605185036) (lf 2056413) (lf 2056413)) (node (lf 7986815033) (lf 9003074071839315427408) (lf 7986815033) (lf 7986815033))) (node (node (lf 15772000427) (lf 1135039058432458864) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 1130511268676403222) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 108861583835156) (lf 1925315) (lf 1925315)) (lf 3490077))) (node (node (node (lf 4899086345) (lf 3244397) (lf 4899086345) (lf 4899086345)) (node (lf 134702322573477) (lf 131952938975276) (lf 134702322573477) (lf 134702322573477)) (node (lf 14966907023) (lf 16846094424) (lf 14966907023) (lf 14966907023)) (node (lf 132507057873069) (lf 118758262374436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12147990677) (lf 918823944650850332) (lf 12147990677) (lf 12147990677)) (node (lf 516139) (lf 7527091331768779194412) (lf 516139) (lf 516139)) (node (lf 103367511405016791359471638) (lf 8560226073697495678984) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443662547) (lf 9076734934150581715000) (lf 16443662547) (lf 16443662547))) (node (node (lf 15369281669) (lf 918833290969448500) (lf 15369281669) (lf 15369281669)) (node (lf 12953559217) (lf 138000521560072) (lf 12953559217) (lf 12953559217)) (node (lf 6241755165) (lf 7231862345302922264590) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 134156257230956) (lf 2056427) (lf 2056427))) (node (node (lf 130304007577765) (lf 15033171984) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 1130531060959739942) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 8560027923010472411158) (lf 15906709733) (lf 15906709733)) (lf 3359023))))) (node (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 819749693805658128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 101166881374235) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 7305658333195195957270) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159822) (lf 15570526312) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057823949) (lf 828759099599945766) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5838921751) (lf 1144021518205829148) (lf 5838921751) (lf 5838921751)) (node (lf 1564861) (lf 9298077842039919706156) (lf 1564861) (lf 1564861)) (node (lf 122610110881991) (lf 8707836055084459556872) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 118759604551736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 56628540203047) (lf 1144013272338382900) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 891797947497889800) (lf 614467) (lf 614467)) (node (lf 15101304989) (lf 9076536752677232869390) (lf 15101304989) (lf 15101304989)) (lf 14020088513050138345532))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 1008916274136809488) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 1130511270958104632) (lf 7181279307) (lf 7181279307)) (node (lf 15638257863) (lf 108861718052886) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730989123407757334) (lf 139650057355316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206733) (lf 7305577260705321746440) (lf 15101206733) (lf 15101206733)) (node (lf 62129856929839) (lf 1044936280431722552) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5973155861) (lf 13423108168) (lf 5973155861) (lf 5973155861)) (node (lf 4362575917) (lf 9371765743541136310324) (lf 4362575917) (lf 4362575917)) (node (lf 6510288983) (lf 82472767504396) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980596) (lf 118760409858116) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416589991) (lf 1080971125838446656) (lf 12416589991) (lf 12416589991)) (node (lf 1630279) (lf 936833944040112140) (lf 1630279) (lf 1630279)) (node (lf 2089183) (lf 7969669061156398088212) (lf 2089183) (lf 2089183)) (lf 1148555359906676926))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 123155772080156) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082885) (lf 972885282054144068) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 91270471270436) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222795) (lf 107213926793232) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564352197) (lf 6789149491433807593480) (lf 14564352197) (lf 14564352197)) (node (lf 16040911023) (lf 1107999869354557520) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684861581) (lf 16912769148) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 9298077847537477845046) (lf 12684992669) (lf 12684992669)) (node (lf 761931) (lf 11812306956) (lf 761931) (lf 761931)) (node (lf 135805189939383) (lf 129755660517446) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 828759099600830600) (lf 1080976073842098252) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 1130511268542185492) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 11812372500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 7896125283639350624284) (lf 1482805) (lf 1482805)) (node (lf 16040730827) (lf 16845946950) (lf 16040730827) (lf 16040730827)) (node (lf 68726792478765) (lf 7305793448880598712356) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161436819) (lf 10940022812) (lf 14161436819) (lf 14161436819)) (node (lf 532537) (lf 138554572243056) (lf 532537) (lf 532537)) (node (lf 1098997070428668052) (lf 7674728314962298044424) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132507057856721) (lf 107764488110136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1351717) (lf 1080971124496269356) (lf 1351717) (lf 1351717)) (node (lf 1144019871287656622) (lf 9298239989218691383372) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1826971) (lf 9003056020057410568204) (lf 1826971) (lf 1826971)) (node (lf 7047159865) (lf 127557845188696) (lf 7047159865) (lf 7047159865))) (node (node (lf 59926403915789) (lf 783712100156669968) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 10403102742) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 118757188632596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 1144008871808172048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 138001998282822) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 1107982275423682582) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 123156980039726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 16846274670) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 7674674288259443916838) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117657878806662) (lf 11678277678) (lf 117657878806662) (lf 117657878806662)) (node (lf 2056381) (lf 7896026214343152943150) (lf 2056381) (lf 2056381)) (node (lf 135804250415255) (lf 9076842994153359736840) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 134152767569976) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88859811120685952352403462) (lf 918834390481076278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1130522262853320712) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 11812323342) (lf 16980353229) (lf 16980353229)) (lf 1139548161054572732))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 7010555477762724118670) (lf 1135019264605519888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1925323) (lf 1130522266074546232) (lf 1925323) (lf 1925323)) (node (lf 16040911015) (lf 8560262110191096102934) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (node (lf 16175079633) (lf 81372987424776) (lf 16175079633) (lf 16175079633)) (node (lf 69826438291503) (lf 12349472824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261056277933637640) (lf 13690830915) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4094074909) (lf 7896125296833490157620) (lf 4094074909) (lf 4094074909)) (node (lf 729175) (lf 7231862344203410636812) (lf 729175) (lf 729175)) (node (lf 7986896951) (lf 130855037943876) (lf 7986896951) (lf 7986896951))) (node (node (lf 15637880999) (lf 918844280247222339) (lf 15637880999) (lf 15637880999)) (node (lf 98531217821732469624815622) (lf 1130533258238197772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348696) (lf 6789140490831622602772) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 1080969475564880044) (lf 6420241642551826022428) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 114912724033677) (lf 1130533261996294212) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 972874287541846052) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898509) (lf 105564055535632) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 117661435084876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14161584277) (lf 828759097586679816) (lf 14161584277) (lf 14161584277)) (node (lf 62129856946281) (lf 1108004267401068632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1573020) (lf 17046683715) (lf 1573020) (lf 1573020)) (node (lf 4362592311) (lf 9371954895824997842998) (lf 4362592311) (lf 4362592311)) (node (lf 778315) (lf 9076626823570268815372) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 8707836094666878156880) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1044936280432230536) (lf 1080981569252753494) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57730333745223) (lf 1130537656821645332) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 101165002326036) (lf 1876163) (lf 1876163)) (lf 3408153))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 95669054717996) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027382927) (lf 13959913552) (lf 14027382927) (lf 14027382927)) (node (lf 68727060930605) (lf 7969885242734605287460) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1946329093) (lf 878296495806578716) (lf 1946329093) (lf 1946329093)) (node (lf 12953526453) (lf 8855220876281263800364) (lf 12953526453) (lf 12953526453)) (node (lf 65426915254343) (lf 107761266884616) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919587536) (lf 9076689898154307928120) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10773348923200854310916) (lf 864786796906020910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 698134917183275016) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1663131) (lf 6051198666989325418510) (lf 1663131) (lf 1663131)) (node (lf 1693417238545760312) (lf 135254426697816) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 11068532865973856059404) (lf 11677319184) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135754527527676485861384) (lf 1130537657895387172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 130851816718356) (lf 7047258181) (lf 7047258181)) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 864790088797028368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906121) (lf 138004279984232) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 7674674279463350894614) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3506553) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395921) (lf 16846340214) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127393965) (lf 114360350015526) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675913) (lf 12080144436) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 8855337970971087274030) (lf 2056383) (lf 2056383)) (node (lf 135804653068487) (lf 134149546344456) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781798452) (lf 8560181070686570725444) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282290311) (lf 1135007172595253302) (lf 12282290311) (lf 12282290311)) (node (lf 11953940559313576148996) (lf 1130537656016338952) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510338135) (lf 114358739402766) (lf 6510338135) (lf 6510338135)) (lf 14093884496544902529118))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715618958) (lf 1144052852273938448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 1130537659237564472) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 130851950936086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 3539327) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353737) (lf 7305586267904576503816) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 936857585956028486) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269907) (lf 14362894422) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 9298239976024551850036) (lf 8389107741) (lf 8389107741)) (node (lf 729161) (lf 9076536751577721241612) (lf 729161) (lf 729161)) (node (lf 69826975260759) (lf 8560226107782356140102) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15637815461) (lf 1080973872671359048) (lf 15637815461) (lf 15637815461)) (node (lf 15503909063) (lf 1130531059349127182) (lf 15503909063) (lf 15503909063)) (node (lf 15101321433) (lf 8560027921910960783380) (lf 15101321433) (lf 15101321433)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 3440987) (lf 1543626759) (lf 1543626759)) (node (lf 92487031301390908245950482) (lf 7895981168451274506268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793800333) (lf 16845930564) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 7231952429390097743908) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851336) (lf 112163272884240) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3825655861) (lf 139651667968076) (lf 3825655861) (lf 3825655861)) (node (lf 14564237461) (lf 11812274184) (lf 14564237461) (lf 14564237461)) (node (lf 1657386792662171752) (lf 15839133804) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15033958556) (lf 819749701120606252) (lf 15033958556) (lf 15033958556)) (node (lf 8523341879) (lf 9371864833728054919240) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 108861046964236) (lf 1827037) (lf 1827037)) (node (lf 7986913369) (lf 9003056057440805912656) (lf 7986913369) (lf 7986913369))) (node (node (lf 7181033515) (lf 1080987066810892384) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 1130494776001740822) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 107762072190996) (lf 1892547) (lf 1892547)) (lf 3391773))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337364) (lf 112161729380396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13624729743) (lf 1130537661385048152) (lf 13624729743) (lf 13624729743)) (node (lf 110016382146554406048989228) (lf 114360215797796) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12147925139) (lf 900809546141335580) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 8264952087519248678956) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151174) (lf 9002902895471056437256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367650955440) (lf 8707800052675719594040) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15369347237) (lf 864790095440904244) (lf 15369347237) (lf 15369347237)) (node (lf 12953575609) (lf 1130485978969063432) (lf 12953575609) (lf 12953575609)) (node (lf 8389402717) (lf 6125057700878335901710) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 134155988795496) (lf 2072827) (lf 2072827))) (node (node (lf 130303739125925) (lf 13422362640) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 1130511269750145062) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 792723704437309462) (lf 7852564549) (lf 7852564549)) (lf 3375405)))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 1144014369366392848) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262138234951729288) (lf 138005219508342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798631) (lf 101165136543766) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 117659824472116) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843385361) (lf 78074452492296) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368015970476) (lf 882806693846089784) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5972877321) (lf 13087719478) (lf 5972877321) (lf 5972877321)) (node (lf 2056363) (lf 9372080992216517935150) (lf 2056363) (lf 2056363)) (node (lf 8191327264458147414166) (lf 8559955859918876213260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 8707800059272789360708) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879637157) (lf 900827140743299136) (lf 11879637157) (lf 11879637157)) (node (lf 112713432342661) (lf 698136016963354636) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 130851414065166) (lf 1843423) (lf 1843423)) (lf 140204310388959))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849709) (lf 105563585773596) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344237589254090412032012) (lf 891820488761327684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161865) (lf 7231871364596804927524) (lf 7584161865) (lf 7584161865))) (node (node (lf 918828892453707908) (lf 1335312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968418967) (lf 138551351017536) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728659) (lf 82472499068936) (lf 1728659) (lf 1728659)) (node (lf 16175194287) (lf 1044949474571255888) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478164998020038606868) (lf 16107044899) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 7896107283534492270646) (lf 16980123837) (lf 16980123837)) (node (lf 15101272265) (lf 936845488912203788) (lf 15101272265) (lf 15101272265)) (node (lf 135805995245751) (lf 8560262136579375169606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416589961) (lf 963882483530252364) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 1130494775867523092) (lf 1646665) (lf 1646665)) (node (lf 15101305041) (lf 891809493175287828) (lf 15101305041) (lf 15101305041)) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 7527082315773431414812) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 1130533262130511942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 8707691955289546227748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 131952334995472) (lf 10134659219) (lf 10134659219)) (node (lf 466999) (lf 139652339056726) (lf 466999) (lf 466999)) (node (lf 16443285653) (lf 7969822176946659196936) (lf 16443285653) (lf 16443285653)) (node (lf 132507192107241) (lf 7674728341350577111096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351843) (lf 918841537910636588) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 8855401037858544992332) (lf 17114341567) (lf 17114341567)) (node (lf 1810587) (lf 8560262104693537964044) (lf 1810587) (lf 1810587)) (node (lf 7986683961) (lf 129756331606096) (lf 7986683961) (lf 7986683961))) (node (node (lf 11745452171) (lf 1135039060579942512) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 1130512368188047382) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 8560226080294565445652) (lf 1925283) (lf 1925283)) (lf 3522845))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702322573461) (lf 138550008840236) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040648847) (lf 1130533264412213352) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639757) (lf 8707908128071660404772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810733704834072708) (lf 918841536836894748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516123) (lf 7896107278036934131756) (lf 516123) (lf 516123)) (node (lf 103367511432038939215052822) (lf 8707800026287440527368) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662515) (lf 114361557975096) (lf 16443662515) (lf 16443662515))) (node (node (lf 99517413499013) (lf 918841538447507508) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953526449) (lf 828747552714588168) (lf 12953526449) (lf 12953526449)) (node (lf 8389369885) (lf 7305649321597894688782) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 135255903092846) (lf 2072701) (lf 2072701))) (node (node (lf 130304007577741) (lf 16107044880) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906183) (lf 1130534359494672422) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 8781388851895389683734) (lf 16443580645) (lf 16443580645)) (lf 3408175))))))
set_option maxRecDepth 524288 in
private def p28868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffc83f50c985560c8a863c385053e420c8519097a12e20d2862c4590749430e22b844b0ae142b630090aca18314442b850bf8b4615c285ec5b70a8142ee1c1839689b70e3431283ff09b542e630c904ea16f050c02080b6a16b06443a642c18dfe0c8a15ec2bd05820c8a435c89d10d6171a859c83320a142c60ad805320ab187c82a50af8caa1a72856c3f50c9d42ae14a8112a1530e0c853c02b072d1f063e08828a14b056c30f829f0319428e0ad86210319428630e87bea13f0a54276874ea13b20d484b818aa13712ec29150999f9e20ca84bc8590fe520c64188826a12b176c365509383fe116405c45098a1214142b85091a09e423e81a8872a11b0e0c2fb839687570e141d5508b89761482844c6fb0c16179a843c0410286403a842c29f0525420e30e84f5075d1f0e42c87c2859f18c403483bc859b0b3418882cea10300e4831502982b240a2149c15b052541fe28683bca0fb002c003810ca0f7001c08742938c2e01740c6428f85260c2414750798b460ecc28e4fd78b4e1aec3d1411586ca3f5a088c1150026044283bc42909051a8e06f80fe8d3f1a8c2e5869ea0eb1dc42bd80a1203a19d40f79073914e1fee44587fa812312242408091019541c63078182899f133c2b8506f811202d2836c6fb0e4d3d4637d860b0e4d0ab615982ad0645356e0508d5a9df70d841634d679df63d446b38f4ca0d7037c08750698b92172c3654f519df63bd26b3c7651ead358e3038fbe9abf359c6b187631abd359e3b387651acd20c644d8831209d05be0ac802f03ce05ba77dcefb1ea21d8c7794efb8ece1d8477d506781fa0a32832c0890195418e04480b88ea33ec4191870304c91d363a685d50ea141860b0819d8c660672222c35d088922de45b8815860a209440a505f854622cc407c895101d4176262858d01ea139282dc779064541663a58749058a147a807c089016d3b1e25e87069d7f3b1c75f4ea7a01e3a9a82bc16303b6008a3dfc0550f7d415614c818ca0a700542f350518c42413e1c283aca09b0e1403083ae911f2204447504b84b20c8a824c1610c5e179a3e0c89d0f81411e3f588728f7f0e141d6807f1062226c3df504583b208ba821cc3704d62f3a7c5c7711f153b1e76287551d8d410636480cb090540fe2f3877b0e0215c281ec40b0c9d2ce616f82e7167122961828819115e2042450c35106d91ed645087b510ba16ba449c8a50ed61ede3db8892a0770cac3c150398aee1e021cac38307290ea61c283a8a06f1f8481ac89b106140ce0ac816e8f071dc43c1503180ca02123c0c7710f0140be3b883310f0540ae3bd902aa05b0e0c2f783d7072940ae37e8570a05309ac2f8803302e1409e0ec808f019502fe391878e817702ec00480bea03340642d750258b120e6c22e50238ef216943a287a49ffb0d447fe50218e3e1c642f3501f8ee61cc43cb501d866a19d43c3501b8b6240661b8901790c6219441047918ef20d7c2d087a50c560cfc2c287910caa000a2a3c5a1202511160ec823d046911062208547088940562bd866d1f15404e3bc835f0f4d02962c7879080071ddc3c787910df618142f340018006000421b80a4a02314542b84ed38b621e74765cf8510b51f4644a87d09d4f3b2c753875f1da5403e8078ea50eba3b3a807c7670eb63ab2806c3650f51402e2f8816e9fe30e347f844db8a160ef2266c4cd09b615c2804c2c51fe5089604782250195401e0aa8587029d40161308322a007162422f5001871a0fec31383bc9fff09641644ffb9ff6032a7fec32b06e13fee00c810e8f531de43d44ff9897615c2289c5890ae111ae232846b0a2615c27fbc60f00960e92416c85910593fd6086801901951f8e44e87e29fe71bec3a74ff18a1a0fe41de47e981c20c8a3d9c7b30fd1024e09c80929fdf18b431a82309fdb160c21484a708b93fae0ba80229fd31de40ce862f0c661ea27f3c16103393f96071810c9fc7037c0864fe183b208ec11a4fdf81f603d40114fdd8bb61c9a7edc58909c53f667e585b09faf1de42d386c90f4d3f560b0863503393f4e2c184b108b91f1e44887c690fb224443e4fd18eee1e427e7c89d1051212645788489f9b1f5c42e47f991461fe27e5cf8710b9213e432884e9f931edc4254fc784820e027e2c82d10b21f9a7e1c33b1f5d21d6414889d10e93f0638883310f093efe32a869a910b221436c4fbd83b208c27ddc6250c9d3ee60ec869502ee081a7dbc5ff0e4e17543274fb58b921d2a456c37511512226315874a910b22b445788848f731ee44444f9f86663e7a7d9cf85113d3eae1978faa9f63058c0b283229f5f07641054fad8eee0d2434b87929f231dc47c84fab8ee215fc38887849f270d3c7c94fa990361f5e45187d69f4f3e541b64fa582e60d041024805914620127d1c38f072215c27d0c66f03dd3e7e2bf866f0f0d3e7612c8f9b83b20d041914f99826615fc09f4f978ee20b8c388836d0f063e567c3881a9f27094c1514f918afe1e12434c7e10fd7226c3f54823916e0db43dec7bd10451eb63d688690b8d1ff645787fc9f1f037c0114f8d897613927c5c6d90f0e3e264438f87914622827c2c8af11591f761a082068f7722b445788188b6b0ca40998371013a20840a083758f761f721b9c37505e60dca2d9c5b50a8616ca7c1c2db069e0dca7c0c42f0901) (ReplayFast.packedGroup 6 0x1ac401c808500222b1408387ef028621fc8448dad1c7921fe83a8e588fdf053c12380b48d63033c6948d31225634b22e2c1bf1bf637d46fc82df2111083e01287c91cee083c0349115077a18442e282cf059a435c35880cf1a6a34dc3ae8d2c8d6328940838a18841f06fc03480850072083c4fb45c59bfa37d46ff8059042a1b4c0c587ef0fd621fc43985c50d6100963e480251ae639dc73588cd224235f426b8d6f038a04646bd48cda222360c86382cf09aa361c3aa8d84804b00940d888cca0eb04646d948cd804a019c7fd8e6b0f9239dc88e81ad119936b608c8daca02b00fc805c601074900960128d2f83863952012c0251cee34bc0df90d89c03185c3108e709a5f39dc0128e6b0f924474466d07509ae444c08c9014804b39dc3e48e6b00d23fd488a83bd004a17240df9097007e0e9421490bd090d009616780691fea0ef43088e01059a435c04284eb004a00fc84e8d2f019e021c46680dd1b6e0f5c6d84e6b9cee39ac80581c3225139ae735912d807e01a4042512b852e4222046c08d016d398e7318e5aa253393c1e48e4ca24f189486e5125a1320eba891c4e30ad2117280fc42908b920c630a805b006220c48164e019bfa37e43ae8e009cd7407c0348ff51cd639a41eb8e789d03181c8804e639d02398c3ad8e5ca24301a47fa511f885a024a88ecdfd079637ea466c059223a23346fc829f1cc5447602c88cd052e0a6470048cd82b623340c687af0fe535f66bf83c11af9083e0678d2a818b083c062511b835235e2694c0cf1a5606a469447c980ca1f2481851199cae10dc6965075a0ea39c41eb8e669a5f34d41eb8d2e9cd70f841ea8e6aa22f17bc32051158c5a0ef2889ce5d07963962888cd83079635fa86cce4d07963942863cd8307ae35f284ece4507ae38fa84bce5107ae392a844d0512107425c851502d886e40b283ac3cb078239aa82cc60707493a063af87671d0140f62b085690905402e8058e6f079639e280fd01f1cde0f04734501f87aa0f247334fe98aae3fa280ec59f20ed40566db83cb1b65402e1f083c91ce13fee31a83bc9feb189c1de4fe98ab6120a7e0c63320b13ee63b890149f43186484e4f9f866a41d27c9c06b1fe922be0358ffa914705847f4489b866a3e8244ac38b222122461c59088911701848634881870a420a43cc06121b121c60ac900a90df1dc480e40bf8eee02fa3c8c7910a8d21b62cd901e90cb180481e413f826604fa3c4c7710f1105b60ac816c82e305640b841418266050209ec13302790e661c1839890c70b547c9418f82b6063a1d7c385075d062e0ad818a8313056c0c447998ee61e623cdc7730f351e5e3b9879690b308ec7dc48558ee23e7a429c7711f811e163b8878487630e141d847878ee21e1a3cec7730f3920961ed83968fbf20943ef47cd904a1f3241fc86510c5205e432883e8fa721943e947b1902e1ec23e2c8170f891ebe42c87ae906b216441a48459116211241ec88b10791f2e44587ca9077225441d4807912a201a3d5c8a30f550c1645183049083228c4204653915e194a2aac8af0aa92036457880c84af220412b48479122211a002c89b0009194e43c86528b8f21c42e3481390de171a400c86d0b8d155642985548f5721542aa430590260c1212bc80104ad00163d580048f5f1ebc00247b18f620012851c06121450b3e1c682cea0e3057c8384ec78ef63b1a0b7c5f502dd3f5e3bc8fd6a0a3018482840a58eee02927f8c0731fe10896036822481d304dc07447078ef61c1a0f1c16303c51e8e3bc87a28f4b1de43d247a78ef21e9a0a5c1350295060e0af81828cbf1df432f478f8eee1e3a3c6c7770f191e2e3bb878a877b0e341de426582ca09923c9c7770f253e4619b8f90874b0e2c1d250c18b4e4302876c63121d9408e1b190229fab01d47ea4ff787163fda7d6c58f1f59444622783a4a21f0c6418982c8a21b12ec28e47c98016043a107c7c9104d0826104830b041d442e35f86f2a2131afc37b4397806a0e5a883c01901694416200838d0a160b3a881c6550d310b0e161810ca18b181c8624f9d86c23e723fac8170fe90aa61548322a20310a422f50ff80c60212823d0470c813e0632a8f80a1fb18ac32a85e6a11f423c32050fb8ad2148a87cc42909010e5e1c185ef072d13767d4836a899f137426750d582b608540c550a7870617bc853418d82b6063285cc15b0c2e43521d6c385052a0eb4851509d82b642e410a909c875b1fd440b8837075906760388161058a06722e2c5c50c8143de0a180fea1eb031c01148578b02170a425c4f70aaa212c44a8856a123185484850f38cae15c2878c1f906454306364900c8a2f145c860507f80e641fa265c4cb0ae143be23e8570a1db0e34039851b07793b4e2cc8ed2a1d704ec874c369029d12262148570890b12142b184888f93226c3e4487f912221fa873c3bf0109220e35887f5102e220a872c03f0109204645788110609118e2c48462a1c7173432750ad8c4e42b2870c3410521437e2cf85c2a1bb1bec3a450db8bfa195436f869ca1b30a5c85144eb80760212273c4e70ab213aa859c33b040922762b485630a3920a6414889d00c242ca86bc0390109435614b818ca1a715a428e50c58716011486250d18852121a82ac15b20a9433e0a180b6a19b1c0c3a550cb8286053a83fc627071a)) (q (ReplayFast.packedGroup 6 0x458e1ec83d71a2145867908cef07ca3caa8afc191046545760cb82cca2b71404241515986961e3a88cc5932231455e193911c846f18340c14233846e0c4c119515580de0ef2437c5751d8e21ba8a9c68b08b545360c882cc8d7b1af48a65151910e1b6a8a7c191221e08c28a6c3650f4d1eee3dd879aa29716147e851498d4a06141ae8230a28f15dc429514583aa3e7a8a1c4c301d1450619f8fd0a27f075433880a303dd44f68768ffb059144ee2d29012a27310c4049513781d6413a84ac5d5212944d62bd8786916f1dcc3998253116e1e6a899c7791b0944c62d39012a25f1aac3cc51298c1a18243c951218cc2447272bc5991cad44760ea81eea23719d42bd8788a2330d2c7e851138af621ba857c605215d19f6344867d0bcd425e2cd9096a2230d4c3cd44fb909e13ea44bc83f112d42ae2c283490b420d8c7e887a50f4e1a048554f7f86923dfa877c6ab0f3943667d38784a19f19b4863c36d217f3e543c350b98b0a1e3a7bfc5851efd42ae3158002a13b3e143ce48998f7a226284bc7310f35424e19b857f0cc21e1a847c4bb0a3d41d61db85e6a09f1c241464b3f8e662cfa816c06d004540263558e789f7319b43c04d618b9a35827c7c4991f713dfe3468fd09d8f22a441f85aa9cf701cc7f14e79910a1e72739c5270b6539c6078813e9cdf22c47c388529cd70c4c1034e698e663dfa733cfb30f09398e3b58e618f6e22ca72fc4c90ae1397639c879a9cb7041c1514e5986ae395e399879a9ca3094c4084e4d887e21143ed484f909e22d2725c8a7108a110a703c20503ba1a626b4c6050e4e35862ed8698999335346b087651ad132c60c8822e80a30144664806100be32c2664c0511992017465b405180a2014c02a8e069c8f100c8904e4580d63e3a721c621031534ce0368d328f871fcc1df87c300fd39061918e3f8dfe099232ec65d03c534de23285018a0e14042b84613842a34da23ec47708fa133a0adc61302b538f63008407112b011444a4e0188ee43ba6ffc14320dd37e61368df89bfb17fc3274dfb8bf60e526fcc5f902e137de1e3904e8f7f186401380d30f7d37d6215865e9b6b09641654db389da36c62e0854090eb0e5443a86409b5f104c86b4dad806a09ac0b84d8780ba0a5c0c64829806a20a26c2c4bb217d360e2c491009b0320bc3d981709aff050c0a84d7d868e081a6bdc06321ad35e601e80849aef17ec8198fc5217535ce2d1851c9adf1f8c0b84829905242ea69cc037217534de30b818a9a6b407c2148557090134ce116862f1fcd34c6262870301d1132e26984ca9a5f18cc80440018002395232cc1f90cb21fba696c35b07011eae2d787ab10b934ae12c82889a5309847634a2583c2179a50cc5610ad2121a466c36902a921fe2148431219d00060d48000908f159c2b784829063174c34c482b8cba1fbe04581e28f8f16a40aa44a38b121036214845a872f0d8c19140c58b520542043c087018a21fa02bcfe921bd009602e90b8800334bc00040058b02138a000ce55004a0efc0df8001000a391472e912b1ce206fc72e8401024239e2002c001037e00941df80571aee35ec14b9089000a35fa02bc001004a015c723415ba09e1b4c8474057837e399402b83bf21721fcc41a9051024239f42008e74800306fc01283bf000235cc6bb8d831af600142518d7e800b10043b38d808003380c0df80250102020c1df800102b6103420c87c71c8e39dc70080051cb2395c82885ef211220cc81a82951f9e21cc08991170032037c36a8daf1cbe00d40ff87ee800b01640028113052a06343f98397106a41443b184d91ce5001602c80df072e00140c647ef872a10cc05c43978fda1fcc7e7883520a2399c1cb8db2881b056c0008025077e1f1c0df808101060efc73b840d1cb238f430a9051211240d414a88730226006484988251cbd103620687ef081a020404183bf1cee38043b38e6f20a2422481a829510e6044c00c90931cf620962f586d50c81056e0df8025010210041fb815b1c7a01648358e5d0c2e396c72b8daf1cc6209431888270ec21fac730818d0df60a543a7415b82b639e4093906b1b6d1fbe3b38e4282b71d9c73e40db829215c2018c0b902921222000c1bf004a02041df8e7700021f1c41587ef1a7200c472088311c7d00c60ad84a300620e0c7334031810e016470084a31cce00c406d47ef877e1f1c20687670fdd20ae72c84a31c791fbe73784a31c851f1e7388e4509474224002c295022100060df802501020efc73b840107ee1fbc8358001119a39746969119019e21fc4158535108e128a000c3831c8636d46998e7902b6016401680cf010e21fc413882b000a1f1c0768000919b049c3b38db68fdf395c734812720d636c206dc87f104e1fac002818d01b642aa107c42920490096107911b041e06c473b87c9004a083c3f7805700ce3fec0d681a91c9a392409088cc81ef03dc07448cd9ca23924727861521ae413c69588331f9e21fc72584d50ec6394a43fc03120591fbe0d48df68d630d6c1c08309058d083e10780250f921ac40e287ef1bee391c8958e488fdf448472646b18386083a167cac5020e2aa2107c20f059e35e22e2c107075d0b3e1078d830f9200946b98d77059e35fc0df912b1af50b3e1678d870eba06fc6bd420f9caa083c01287c90b8a06fc0128e7713ee) (ReplayFast.packedGroup 6 0x1aec180527d8b4e45aa052c68b014949ee19491cca4f3169c35d91caa4ef0ecc242527590360dc2939c165249149c621d8edea4df0c44144526d8efa0774191526b8b4645aa14ec29d042d49a6570889b14f5499e33781d503d5491605992448603169c3d342138602084c15052659f0e1e1a87ac0c921e9497e2bf833724be04fa931c0f905ed49860e4806703a1497e4568f90a4bb1fec3ed525ba0ca001c83152598b1a3e8a079c0f301f2008a288c1350b4e10a42c8851109013ea67d48370a4af162491a50678686419a92ac655040d494e0c28ffea4a3041c096524f8b4e1e9218ec31906160c74512524d86320c2c145518f871e463a4b1c25d0e0d25864b089630bcd27663e9882093af275c4ec85e6960719bc581524b868203f42c6814b04060a3a32fc42f0cbd492612d8022a48f16241cd921109c1475e19a857f23ae4832922c591029548b63a1922ca4870c8c0e981eea483162422d442b885610b40f145118ef240342b886310e0214443a74b9f8abe15bc5cf845e944b3ec45128322a47f1c243c1523d87160e3420c52098b9a17243a7487da4120a423f2c87d0fc946ae1c791aaa4630d0491848a380e2228a91dc7010bcd48e62d387a2a46f033c6a352358736116a919c08f03c548c61038279064548be07e814aa45b1cf42f3522b897a1382903c675240d48a60ee8df4a44f1294231522589ce13842b4814308c1488e7c880eb0e12139a910c7d72399487e2529024a43b0d1c059820a9b0702cc6c1521b85ba0dba7cfc32b22263e7c45582fd24331ef41b85217849205cc8ef8288a42b0d040b9824923be0a42909c7bd23d548462b4845aa41f0d0407e80b3029544d63369134a41b15fc8b4520b84861ad4378485590aa15fc456916882f705ec2f3520986320832903c0a103dd481635986b70bcd480e25686f6a40305cc0e851e78b46121a35ac6b50d72179a804c3592011021e06780869da71dcc7694c438b3e479a153c3c5054d056e1e5815a987f30fc62150ef86b243ba740c4291d0147be11f91eea08f17e48234df780aa37da8bac58f22e939c61978e7090ff010443f4d7780d6043a309c0530c251dd601b8d768ca71dd4329425782ba095a8fbc333231139761ab8e5ca3d3167c8fb51dd8b3e47a28edc33723b9446e2c191da9bf700dc6fd4e4380c2390a7cbc335223534be2878d2e9103017c440445586563e5a13fc60908a9038613f80e0a3670e348d9514b867e452a8acc59322b1405620790149ff701d47fd5071809641c287ec35f202643f43d251ff8aea12542d851898afa46228fecff7218a08128fdc0fb029544de19b857f0fae3e1c09f91371f213bee0c88efa9cbb166c72e51f98b360d4c39887bb23d547de21484a7090d47d62c184b50b8547ce193836aa39b15f48e651f18b3216ba740ce8108b947be0ca86b91f7947b62cb85790b5d47ae1738372a3d3160c25385c2853b3e143ce87990aa20a7440851e7895e121c2ad85c2a3cb0d5c55451e38b5e3b2c3cd4cb186c232c28f0c5450a860d4c39884fb0f35477e18c830902e6081a816c231046a022481651dd8afe05028edc429094e117a8ecc14123af1f7c4558786a3ab12bc2e151d38a72170a8e5d1cb090d474634b80a4a39f12a488051cd813e05028e5d06500de120222ac0430406060a17dc44908aa15c2153c615005617bc297912521750a9615382fb054903860708e3ea393391c2d18403202a162425d8488a38f16242148d84a38b142c3a6504784e205c20adc06102b5062e823818aa387129483b4b73824e2dca7e2c5fb1f8942362fd803721193f1601b8fc49f4301847d0508da11a09c46c051c1a1ae071a8dfc68f016d414e00b90529f8b0e547e29032a33f101c8cf51bd88fe08ba6d6c5fb1b5946ee1f8919e9fb33f643c351b99f961e1a62dcc5b078e312a8dbc6e90bfa1a72478c8f1013a254a8dac869206546ce09b813902c201d40114bb58ade159c09c80cb044612025cfc56f026a157c09c80bb016a011422d4b8b8afe0cdc3c34b718ff6207a5b7cb7116de03340678b8a96df2dbc0688ba696e32dc45cf80d3176946c609a814e8f7f0f343df4b87970e2e428d7c13502a146b631083b0889b181c01f8409089946ae1c68480a3531afc1184153826a054a7eecfdd0d3545f6023917c987f11b45c383df07a630fa5c3cb87078a2e0a621d1a907be0f9462151a997160f5c5c151a78146281261fc46d187d469602486a2a34701541d751a18caa41228cfc607089946763038405089b11341d2519b8ba61a828ccc7f3106a0ec28cbc03f0076138a8cac43b07be0e528c9c2b520f94646441818aa31f0e34245518d8272032a5d1d18d087210d45d1518d974e10ec62143f587ee0fd40e5518b813e231a05fc58b068a02fa8c4c0a3028119ee33d86870bcd461e303860509c146161b7880f1039460e3be865b8cb615c28c0c5791ce145fe25d853b09c545f61438236a2f70e2c1c7845aa2f31a1433c85e68e371c6c39085e6a2ef166472b8ecb0b5d45d63458460a2e715e48b44e5786ae395a8b8c57922d23f342d8516f8b6603543e6c7cd10cd0bde057814a83e715a42b1852083db07cc17b81eca2bf090c8af516d8182122a87dc5a321f6122a8b5c4a921a145a6199809d0281459e2148460a2cb3c7467e83c71e6d))) (q (q (ReplayFast.packedGroup 6 0x1ea299bc337266d4da60588204a6cf1c142618264a6cb09841645363847606441b08fbca52f0d4c94b43fd87fa02129b0ccd71a8e034c764535f8ef6098c191535d8bc20084132535b8032002c05b4185901a1e6415086a5030a3ef29acc33b26ab1a349aa53578cc2059c97853558b163f429a9c6a50f2d084e1298212a6a31cc43b54fa986523ea29a7c33122694d360af816103914d2e01c80b6a6931724365505f820e417a109c7730e66084a9a3c6610db14bbe03c816725dd4a2e37d874b11124a2a8bac38b071e4c848ba4237839208dc0e753458d4a08c2946c6fb0e9549761ad871385da0e02386c70d0e26171a8c4c6270bcd2d3e88e925d23112c6e459928c96232d3c588835716354d0e2c5878ea6831b24118533f99620c6477d412d825a1f62113c34f23e5023e113808e846f00f411b505f86ae1ce482f8e5ca67b22ac3c14fdd8c0a3f7299dc6ab1e194cbe3018208a30b15fc9978faa90c7461443153398afe39c2459c253116222cc402880f0f6e09dc151811b0ed54cde96d88ad22694cd62e48726a667091495053318bfe1c9a997c8a906ea39c23c4c57f066e1e248ed532d8036003405b532b87220e2c270532989160ecc25c53278cae122a992c06308394c8e008800701714c8600e800f01694c7e1a287230f190ed62568643076a107298ec58908c215a42744dfb877e37ea98cd07d206114463648510a2d71afc8b553158cde323297dc67516c5021e0438154a5eb028406c528183be02a488f4087a5020904043528182aa0bbc94045db8bb6174c3a752d187363f6a961c6050d354ac6319874ea52f208c3ce528182aa05441a192a1010d49a60ef9138a4cf058c0b08230a4c710bc6c24ea99d5239240f38d3ca4a7182434d4ff98d861b1c2f34c9d8ba61a6a32ec5891ff1023e047865c819b4b0c64e80cd01a234fa91fc6390db9480e2c8834324c541d63269202810f4b4404350738fae45a272dc7351cb53e5e25d84e909ca14ec862484f909e13da6cfc4c30ae103e61a180f9250135fe193837096e31c8c833412d8fa204b2448c487090a10bc83a47ff8512183414646d78b4e1aec21484a92395086e394852284332dc40f7417b885212a424386b325e9021e0aa80bf02a208640438343026a0d7c3bc8fb1127a169c80986c10d8a03f4833828f04ba05ea10ccae31afe05441a1931514f6021c19a8a8f03aa2b8457286ab0432086c3fb86d684374bec3b88f850ffa0a743cc8217155e1ca492942198d56075419a877106220d6c1458aaf02ce0a743fb9266810f2b8c0a88343262a41cc1af9319026a1de47d887091afe0cd454781d51f2e2b849588ad10cde164404388910ffe086c10c8355030a2abc81192d3115e36746cf86051f7d22461a187f90daf4a5c9344087927a4ac4570835f0e12030c2d3842920261e9481587830c561b0445385e711221fec3dc86051e5a49a436b80870db141ce98a8d7f14f62a3c5718ae115ca075497d83350cde1aac91f889f114e1ff43fd87b9043641cc934531b839207440338fe6a63335fc53d442b88560c8a98bc343252d4c56126815106860e041ad8aaf05be3aba989d25d03dd4c463048fbe853b0d643fe829ca61f19340e7530d86a60dc2985c06b0219084e1aa8f85101a084c4085309808a41ba983d065000e41ba982c49f01b14c0e31f86dca0e7033c36c4f97866a3e5c8399206a60318c43a54b4f86aa0d645a752ff8c661d2a97ec35f07011e263ef8788a5f70d6457252f986be49fa97bc6050bfe1bba97ac4a9090e1adc2f3867b0c16116a979c56b0aba138a930c0a703fe498401152bd8c464af28b6c8410f96110c06a842522d94bc60ec823b040d4b7e36092dea5df18e40e652eda0ca001c80752eb80a60632974c06909094b9e101814aa5cb1a34735ce6b07014b8e1aa928ca58b1ddc1a0859322b24464142827b21e2052a13cc34104f24b1296ac35d25a905fe1a0817f25314b862d387a70f4a1b0491652df8d8a1c6a96ec3410e421a4c3c652db866e47327ccc3371f314b661da84849aff055468dcd1b06ee346c96c831306220d046bf465f8cfa197c2f34d7f82e635fa96cc3791a354b5e1e28cf0a5ab08f41c052d384b20b1a968c2ef02a94b3e03e8537025d346e68d8154a59b050c90a4d1b85de346a955c09525554b2e5f4811717a94b2666b8dc7022e38428ecc3370afe4762963c11b195d1e264558788a58b07dc191528fa51e335a8dfd1bf04094a9e7c28e5c9a374a9c0aa4c9d993a346c0698d8aa587327464c80cf19a54b06214848aa54f0d049538380a57f019408652bd8c4a1ea295dc3b30b461202944d2891aa14ae6312874aa56f002406552b5893e4ace31f86daa5631a9489852af86b2425a956c42508854aae1ba91daa5530d040bf80f905114a9e1238154a54b3c1c718811d1a114a8e35287a6a5430d741c04d7f851235fc7d2529f8d4a1e6294ec7330f314a6e2cd90eea41f16449075299815a081294bc095245d486690c88aaa45f163491752958af610e43c3521b869e486a949c32b0f094a4611c819f04694a3e6a380cd1b1d4a36399912e8427084c3cc528b832a08c2944c0cd19c54a1e0b98249041149d63388b64a2af455c19387f924e94a160f0865e9f533ea48e652839f46000a3b4c7090ed14a060bc8288a4ff) (ReplayFast.packedGroup 6 0x4c0e41f85b09b071a3c2548d82a533156c240524f8e12486619592192525393e6a081e71c9d4896498890d2226252a8b3d11314012c5624e8497162943f635d85a700c6008c8d584ad0109438e2b4848aa15f36ec66a81231b85414e7068cd5022e370a7f9c83f0b6536ee7528ccf024a36ea7dbc53300fa12741f44d678b2e13da6afc8970b652d962489302969f0d4c41190969617028c3388b4e96074564857911895c3162c810878e8f3f066c36382328e2700c44fe45cb826a172a0c2c33d0e2500c60aa818506be493c0c2877902a20cf409a835f1f62169c809862b0d8200c42e5c593250500c60188151067a06141af838105de172c0f28ae115c62a843888edb0df63d4499883011d6a3b5472a863f0ee9172e0a8833d030a0d7c3bc81351f621e7c2c9915922321bec30285ca8f3f00c40c2835f02a20cf41c082ef24ba06142d390130c5606140a881350ef22b8c55087111db64dcc7f991c716c900c60aa8031030a0d7c927818502a204d42c9911922b218143bc834b06be3ec437d85cb8b4e1de47d190fc806300c40aa45038cc2360a018c031030a0e761af924e806300c408a818486031834393422586c60c02047c225057900c60aa837f048e021c018815115c22b8c550871105ca3c3c7ee8f510b1a3c2c5818429094a116a018c151067a06141af8087048e023c3bc85cb26fa1e7c315839d0062140c0d581c31f6e193c2e785fd0c022b84563849f16163d4c7b087651dfd2c2e3cf8779067a04d41af8fb126f212e4233859122ce15c405480af0a2a130c03b80228a07054409a81850ef22b84563849f0c7e3d648e384b8806304d4281858d0ae2460c21881e306464ddc07a803102950e763a790e30739172e0a8833d030a0d7c3bc81351f62408c3a1854126fa1e7c1ce864f15c22b1c24f85371ea6172c09a84b908ce164491d83a10bfe17f4912439d8a822b84563863f0a6e3d9a047c155030a169c9bf8151026a1de419e835f048e404c360862b011e0c8c3818b6b19922c2c043864b0739332617682ef04c92c2e95b81850b4e404c23c862b08e6091c0a8833d026a021c94c902316160e725b5c6db20a6179a585c08702a215043278fb70bfa1804585846315c22c0c6648f5f01a6344a585c14908b6496a1cec151067a06141af8135048e4a6417687790b4e404c04782bd20460a5419180e30e0611e423f862b08e61b0436d8b6b077e4c44210937b247a018c7a885e720ca359c1ce8b631abe2c2c24c8ad096c73a448448ef096172d8c5855311826a163426585710296131c992906496d711e423f81850d821b6c0a88541256e01440e6931120e24e2c306817d1ace4e249c68d5f01a64e0c65f8cf91a1213c45b5538d99c63bc47848ee7054e3c1a9c5c5e7001e060a9c4c14908b6418a95bc063256e02129c3c0711fcd4e1683881830c12116a018c00b003204d4018529986be1de49bf85a720261e940478750857f05d494c40e3857e038a944d2891b210b561a782d4a707344468186d51a254e0601c900ea6ff006400980caa4773e8c91d8570a6fb44c40c25053a0a60074065537b88fe11cc20c42d182ca007c00a810f05a14de62d3846d2025038e07193778e060992730ce610ed949161a39244a3f716341a380ad23f54dd60388fe4a6e73b6c7ee8ed6a48702549214b6381422d8a4edc66f13b549d66c78b0d842a3a32139c66f08a9059e0b3827296072c0c93a8b0ca6e304d48e353698c36187c3cc533d83fe093a99dc32506e14ca6195878684273e1410985511cb14bee2608570a51716346c2503fa646435a610c631207d2db624980d8963714dc098430583aa0cb41824b118af6214a4edc7110f052216347921c830b06140aa8151223219848ac834b0eee1dfc0438b11048e4744340925d110a091c302813506ba07647d889db06461bfc2f381951ff23ef2442cae5155e2b8454786ab15a24b8c24c88849623456488c834b0eee2db4588835d04820e041698ae5010e2a8409a8605155e094c399905f1dba2b6494581e1238e1a72588cb6d22b21c245728aaf16222b8497d8a8f05ca29ec196873316352db688c9159069604d41ad82ed24ba090457287771f622b8454786ab25f618143bb871905ca3c3432a869d127a179c1728f0d0c56471c788873115b120562d1932923cd09d616b8276830b05540a8881515c60cf4123925d010e2db41ae838115422b941698331155e1c44399835704a609d4459818496db0cf492e813525f62abc5708b6d05a62a3c6128ae525f62abc12983310d56417c7c78ad9238e2b425b6c2d71d5d20565718087102a09045508a7b15c2021c3378ed71fba1c4476d4815a6762c445578a8f25f6094c53d8771066a2b8433781d516da0dfc61088150e224cf25b6d2fb05ae2db299dd2fb14f62b84337808705da0b943888f0b1fba3c3a97dc08715413efe7c3878304d31fe418281eb84d207aa5b6ca7b0cde3c2c5b6933b15c92db67df865526912d965818b65161a19c45b64b03a5f619b458152fba5f62c2a8e8c34923a14d760ba936893b7276c9ae886386920c8a16ac2d510c54d5e10286550c121a6236dc01b002a032a354c6a90c761b6a13ac3311006227c13a9357205d4dbe364936285470b5c151536d8cc20822728c3551ca149462979250a6d7169c2f3922d0d8a)) (q (ReplayFast.packedGroup 6 0x2f32587c03517262ddc1e28119170a135c5ba498d8ef21d321d8c31b062e0b1c01a85650ad6073c447898d0c22191431186270a46325c028831706360b1c6058c0f063e0c5c118877907622f5c5ff829b09ea2c3c5a686ab16950ec682a87f3106a0ec45ec4b0f961e1cc45894a6398ae0f1c5ce498d82be0c6c18b82c7006a073c301888f0efa1deca1185e70aca15ac1c6852306360c5c1638a63131a2f1c5e48b9918c60f1c6294bc98ef2264414c829f17b52f1e5bd8bf9078e2fda531c38d06360c5c16383bf111630142b2856b071a148c3bc8c97053226464cc87311321222e5fa8bdb1852222c61c498d8aca15ac1c6852306360c5c1638779131a26d44de87391872300414b8be4911f1dec3bc92b8806b1dec18b87790636068c0da81b9006a42eca1282c7111e4c04531831b062e0b1c2b287790ad6147c3a64a63807a0c3c18d910514c6183c26a84d7051a060c5e38c2918f22f7a5e3d10514c6135c26a83bf063e0c3c1e58bc7283230b4330940c978f1d8c5e7811917c5298e53183c517ba309c3b18c5102322c9626c8bc694c730a45ef811917921d8c26c8c60911f509485d8035077e06e40d18bf318b2223c5318b250eba30a2592c3c50eba309a531cc63078a314a447c5650ad6148c01e830f0636183c1d284d509ae0a340c19245111e30e45f2811917a1223e187831b051a0c5c163875d17ea2f6c6148bc5053e13d459280f114c51fc644787f098f304645e44c5998f2507c62c5427987a1d7464b4c4588da3112a12c03d284a00d263cc3cf18f230baa12c3bf2061503644a820aa17706f40da8c1697e701a401a83bf1af100d60da81bd182e00d40dc81b503462fca60ac2311f252fce5f987eb181600945ec87790eba307c3b38c15220a143c607940d0e9900d60dc81b5037a209c60b8c0b0ec630743b38c1509aa30342f790bb09b200d45e154238efa1dec0af838b0c1e179aa0dc7630ece506aa0ecc39283a50863aa8c2f09aa30daa0fc767283b1d6c61c541ba83631e63ae8c78a83713543ae8c90a83330cc2268c2c989b317462683c71725505e19f878ea82b182c7c64a33892a19b47ec4a2f945e28cc33a8a2c945f19c43378a2ea827188c31781ca8763017c27a83b08da31b4432881e70ced062e30b818aa7d30d4c2bb93e8a8231aac7695407866a19bc7ec45138852144aa01d403280e33e2a07c03b2061503614a90a2a817502c6848127195d502e09481231bcd4ffe9ff8f3d1e320f547a0540984d609b46f854079e320f747a05405824232faa01d4031a120f1c793540387860f4467753ffa7fe3c9c1e08f52a7ff0e9c1e493fea80304946e7504d8c4241329ffcf2107863cf29fec0371bf11eee1a9859b0f764c32411c82322214fee2c084e0a7f315a42ad84e0a7ef03fc27353f58b3a423a5a9c5610b8528a65a98a29091e28b25a9c49d092e2d4a9dfc339277e0e029f9c49b0942288a735c33b1cd54fc61898380a7df0cfc3c653ed8a6a16ca9f5c58702953e362c085391f1921f61a0817310f9461e2bf85ab1f963e42879d1870d321df4879505f84a6417a9f4c32b23e2478c42e88671f0e1ef4949875906dd224e4499292a7cf1b643dc8860a7cb14c42d952e78b5246bc8e35285867e02926fac32505c62d3a33fc67f1be91a46348871f0f2549ce2cb85270b5d411e973848485030d648f14279826a09e42ae8280854f015415340338066411a8c0c32f230149a606392688d871b0c9425267805239da816d2672059456e2d1915a916f0d5c45b4fd98aee3f6289ec073227903ce1a180f324e60a4226ec32909b94d7e09b935ea7c7254484e93e186b2244284ec599213a16ba9efc50d27914f7678a8f3519d333a41eb8d04a7b70cd43c253d98aee15e448253d786660502932c32b24c9137626e8140a7ab395c55653d38b32165c56f53d18b32280a9e7c8ad22254f36038906aa797168c28f50e38ac2438a9e4c07307794f1e008800701694f1631a85e68e4b13942718725278701141d252e7a3ce0ef232fc5e703ba197a140c34105024b9a9d0cf1519d24e84682428f851e13a2981d3031169427684e885aa783166488853bf86220c1c14550d3a1a6122a9dec59906a6406a9ddc5b3202e0dca00cc019001602e29d1c15f27454ee62c98792a76f302c60b876318394ed61a98ed2a7670e349d753b1955245dc56653af8aca15b424050538a6a414a917c343245d03de25f80f6a75b01f40974f1b87be3c6a9d5c68d263d4ea646b848f11a54e9e1038043016d4e961c885e10bae1d2c2914f159e2a3c8c1e38f3ea747058c10353a1878a33ca78ac3d307be3c52986c32b261928ae518848f14554e7e08e8e0ca2cf459c4f6539d9f961e129cdd13714014e661ac835715094a662ab9298a3c716648f153978b1e116a9cac34324e60a34145815f01e54e4e2c8845aa723057c0b081cca71f4e3c4f6538382be4e0a147cff7051d4e3e4f291f713f14e3604f8a38a71729e456e8675159d03de12d80f6a33717248cd4e5f8aee15d451744d189a2397a938d2711ded4e2600f810ca70705840e3537f8fae47da79acf351e9a0f4c67d4ba39746322a9bec0a1013a290a1cbc77904b20e5a9bdc5770aea2b529bbc327065625a29b9c57725254c9625d8d8508ca147a988c343026a49267d892490645) (ReplayFast.packedGroup 6 0x12341c591db012a2e2c3308463138e2eb625088d6974321b435d89cc96fb1494587c53b11b1275629f85e4938327042c48b0e91b323642d749d186a60dba2f2c5e5071604ec3bf85cf0042003c2f08b4b11ba021c39393f69307237404389828bcb0e2c2f28b7d17411796246838b071a106c2ca859913a2254424685e5071a0084007838f003a43f424149d19186123424b84a10f12271a46cc5990b2e1654246838d071e275424086bb13a2128446c4ba18afe2e3e29a85ae970b0cdc3eb8f87252a476a5c0c8c3092e24c25bec85d0fae3e1c9118f98915b22b45c54b4b87160e442c08b4b09c62d3638480eb24bd2d2e1c5839127f52c961c583910fae3e1c7cc8f9101d61c2427445bb8b761f02589c66126392c3e1c7838b22f6117433089b5812a47623e0c38b18aa315c2dc8fa28f130e3c1c583910b121384920845d0e12198404a87888bdf14a44da42af896648f2027c3e50bde00ac1ca87c1009d0aa615782a8933317242e9869c809f013c06883e500fd19062f88640931b0cd433785770f0d222e32a93490d3121ce2c294168fe713c45f447bf987a1d9c6444753866e3e9c5c546338c2a37da306c77b0ef218cc15b874a876315ac27443af8016001c15a811286433224180c75519290a9e471866d11ad0a1e3f98b89078a2e1201ac28702be00d4153860d0342067c0d293b6850f0a1c01a819f181d0a9e3be877b071a4f12143c3b1050e00d40cf81a5182d0a1e01a8287284618cca0d8035050e508c31981a128390a1e01a81a1033e302c1d780350ea60a9c1438c77023a2f8c3ae8c910a1e0c82143c03506020a1c1538123023a2f2c5dd8d2f0eba2f42180c77b0eee0c023a9c3af18a204a40918b2518910ebe01a81a1075d0c863bd877906410ebe3b18c3c864318cc3a440518ef61de402841fb8ef61de498040518c62142c3a44035806a06cc6124035875e0c8461e80510efa1dec3bc815f03f600d41c685e70c1a320c3a9851b0e911d4e3ac8c84806b0ebc19081fb28462ff401a8c5d189a1d4c308c77b0ef21d243a584ed052a18da0fdc61106420ebc5fe8035039e30f402887790b921d4c318862b18ba3204439874d052a07ec5d687bf18d642241df83d11b6231d20fdcc8118ba00d40fd8bb71f420efc1e68c4d112a31aa0fdc1fb008601ac04480b9019609049d784a702a921ce287812918e91d4e19083af0c2230f4642877b0eee1d646418301050e048c5e643af8c2230f401a830f062e0c6c0db83af0c4a191c164875307022ce2412c731192d1d4e0af86030b8a1d4c60783d1079a012c18f830f063631f463884d709aa467c71e828d041641c23a9ca6318cd0ebe0af86030b8a06dc3088c3d00a21df43bd94230bce303c62b83c7075e307c18d831705921de4602829913321cc431b43af98ae0f1c3bd87790e921d2c276850f052a0ebc31bd083209918461908035172606dc5be45c58efa1dec1c6918886430c841d8c035173901561e9805521210eb62f783df21510c861d88c3d00a21dec3bb877902be1d743b18c950c1a0c0414392f30b8a0eb419083df2152209c3f586370a1e1d343a482950c2218c49758bf88c6f048c5e843218efa15b419085650aba314c62085eb871a30822e2c5ef18ad0eb602883b1187a1d8c64a877b0eee0c0414383ad02462efa1d6c3d300aa4bcc30a8779284e143c1d6874c876330f41d885c50bd61d9c3b18c768bd7137c0948123179517161d88c3d09aa135c3b18123179d0ec661e83b109aa00d43b18b96876300d43b38b8e875f04a45fd4051806a1dec18b877906360b1c1d881b700a22e045fa8c3117b6185c2f58c390c6e209461383af0b8a30a4318811f0ea6142c61743af8ef61de488b86cd075e22244c68c328b8b185c02988730fd640d42e290a2904b00d45c081b7186218dc029877d0ada0c842b2855d02be0e2c3078c2118524244a11862b186a15940af838b0aba1df42b683210c1e3084614804b006a2e040db8c310c6e222c4128c369117185c2f6876102b619046178c2d0d9e46746194825823e1354617463787be0f4c6138c290c62508a2f5c03500a22e045ed83b1036e30c42f58755186e45f408b8bc48bd70ec40db805118622fd45ed90850fd621cc30b8035170207f42f58c3307ca20922f5c3b1036e01446188bf517b642143f68fcf006a2e040fe81fb18662e8431b8c270bd60f9ca1045eb8bd62fd45ed90850fd621cc394861711161904587898d8d9e30d231bc0270bd64652028c3b1036e01444c686370eba01421d7c77d0eee0eba587c62d284631124c6c1b7006a1d745c943af83fa494a028c3b1036e0c6c18b82c7006a1dec3bc8051075e4c045cc43af931a18c41d7498d871a1df43bd877902be179c3068637161e1d4c285898c961f1d8c648498d8ef615943bc856b0e96148231bc11d17c1014618d8317058e00d402886368fe70f4c1ef8c408c6f1dec3bc86370e962e6231bc11d0ef61de43a58be480a300d40288b7b023a2f5a028c03500a218ac5cc83af823a2f92028c03500a20ec40db831b062e0b1c3bc86370fe60a5c5bb8be10e9a2f7c1e986110aca15ac276851f075e20cc7e7876317c613548538bdc8fe718440db80350aca15ac0c687f3106a2634276851f161e2f7c08e8b88961f00d41d78b0f07a62f84626811909ae)))) (q (q (q (ReplayFast.packedGroup 6 0x5c007889702d202140d483bf128a25b446582e516c525b6250898312da14d41728f0708263bfa4c1c4a10b2a4fb442d8f8521de169c4a84169801e173c00e85dd03c60c8c12c8183002e032c0e682bd128a003c2e78183071a307c46588c705ca399478889831de2338c0b490a0983f128460f82e51231307e77f84532511225e4a286391232230c17284a10a6a4fb444b876e9817169c36584849323215c88c8593069604d43bb85dd0b9e1a7412389910296196410185d70b9e005c1c5839109c6302c1c0835b1fce4c6c0e384170c9d302e01085e106ee33241914c01a4de0e024c8c857223217742e7869d048e005c8ac8bf3069624f426c925d1fc6169c2d185351c1a175c2f0874b176e26447674bff89b2052a42bd1590696164c5ff814b09b22df41c6838b1256193442b4bc98b1e2f22098c1310fa220741b74bdb871e0e2c3478bda8d1b1a348a04bff801e007494280b90d1a44625fec34b02952fee1748d2c97cb0ce45f24bf98b1613a25fbc32b21b12fd61c583910b16138a5f9c777026a164c7d14be584b20ba41464be391fe24142ee85cf001e0e2c00e80bd0d4223bc889867511523cb46b5883f086e16ca531c32b2435262612c82e906b60b1a4c0cfcd0b6525ee47d89b10146256a440c35921390ad615a8fa3061a1e3c9958135235e209e3e0853f12cd20961a991e2856b4cac1c58c57006a2fc401b85f7061e0c6c1c884e9056a099c14580fd104a0efc6c08d38904b1ddc4b3838d18ce0e2c62b83c514c6071464442b5856a209429d8be112f520963bc89890bae17843a4882513010ad601a8bf10716315c2fb838d18ce1de42eb8021002e17841368c3d17c60efc29d8d390e92209c64b903511022fa408982b520a230125f1c77717c21c444dd4be1871a319c1c58bdf802e003c0428a6297bb0e3c1c88c93192a15c25edc591016611825ecc4970b612f5e11e8fae979b3b2c2d54857895a10622dcc58110ae16e425b90de97930e3c1c591528b732f2442b8bcd16fa003c1c78391003a2f5c37685b90dce12d461188d3136215c43bb830f063e00d44dd820712b602e433a80a1175d2f5e86f8bc996fa2f2242bc59f17ae12ac42b4907805a241a5ebc5e517992f462c285a10b852f3e11e8fc2979b0e341c58bcb095610625e5cb7d12552f262c2858712cf26ec01688fa92bf257c4e3867512cd257e336866f12bd2f1e2ce851e977f0d748224b7d801e0efc00b808516f92eee7f988a8976f041c49b4b859e2a0f441f383dd1e2d2df61c5838d28052c961e183cf19d52c4e01688fe961f0e341c88d7293af0f6c67a49c191c2238c33788c693070e341c5898292ff413c9ed49618b0645ea2ddc59f235500b62dd802d0f831f041c6838f0722258443e85b70b7a0f046328c670ae125863e0838d12fe258463d83c318c925fe3e0838d18fa0f0c6334961871a0e3c1c5839127fe16fc2dc85708f830e341c587c1091a4ffc298c38b0b6e16f462b8c551f45139e4348df8805b00b42dd85250a62139a3d9c3bf0bcb175c2e7864e805b16ec1c68b85005a0f641e08b1319f100b65c285e5005a1ecc04a91db0fbe22ac587482f87be4b5a3d9c5e50b760cdc2ee85d70b9e0e342f089c10f661f7c4558b8b222644d4330843b12c2275c6aa8249078e0f141048c9b037a35623d9c5e513820cdc592402d871616cc42e87d71f0e2df47cc91db1f222e2c01680950bee19842318399105e1ecc0b78e77267225fc0b9895f241a235a5c2c5e507162e147904ba18b1211725c2c38d07163c642dd83bf07160f344ea8cee8f130f541e18cf08bcb17943c448ad915a3e62589c3bf13a923769e791f68bcb12341c588dd0bca21743eb8f871f32476c7c88b8b01d602543848b1293073bc477383c51e1117962d985250bc92376007813b003a02dc2dd83bf097212342bf88dd17422e1446b920d12be14c42d9885d1f0e2e2c4298661250e260a5c2c5bb16fa2e125d0c48d0b761f5c5c2c85d27c92d2e4df92da91bb16ec1df88dd13ab005c007808491bb16ec1c6838b1e3233bc1e98f2b0dda23724c1c8cb25b625fa46ec38b1d6921f62e085b70b7a31bc6388fa28b7724ac2dd853f169516ee2dd8789a30a260a2f2c38b07223f6c5a688dc8547094c15145bb8bca24ac2dd887d13aa16cc29284a50f1127562dd887d12560e2c42e87d71f0e476c5c580950cc2489a2ddc5bb13aa21745bec7d71f0e476c21d8b8a93ab17949f6487d8bca4fb42bf885d0fae3e1c7c88b8b0e121984429897f11ae3e648ed809501d6483443e895e937f027c72648dd8b124caa2ddc5e507163c841c585e50f8216ec495813b11ba149420885b31e5621747c38f910ec63b9c0ab837f1d6923761c58f270bca1f0429a85ba8f8323742df87c091bb0e2c79045bb8b76139e2bf877f0b9e17841c588dd1306021c42987271152139c1ba80eb1f3116ee2f2877f0b9e17842dd88dd1306021c388872702760084007838b01e203fc6ea45bb871616ec79045e5925627544df85e5091a27022f2c5e5137e0cdc29f8b0f11520dd4592d1cd11b92c3e2bf8853130526fe2f285250afe26fc5c2885d161d26fe2f2857f137e21745be49bf8bca12342bf838d07161f5c7c391db17160254330846316fa216c29d8b251f0a26fc5db92990d4a2e825dbc7d71f0e) (ReplayFast.packedGroup 6 0x235e26c8288919727541c6838b11873c8479e83c71a0520a64ea8c368f67017c6138950843b017c352885b1f0a08723cbc33917f51d762cc879688e326048c043a98d7e017a0a0c3a900be0e3c1c5814108e24e4c3708ec88283017c61483a900be309c352838f071620a42cc84710eba15e476985b105e621743eb8141012a2e823aec47100be309c414859907521a941c7838b120a15dc76985b105e621747c387870cc24902238c4a900bd0ea61c7838b091a490402f86df0d1e19842468bc9184e1a941c6838b0752278c4728577093a26f420c86bf0a4a4f8a1d4c94b075222c47c385770f0e0cd448643a98b32017c352879d06b21afc488421d8f3a0d4c1ac86bf12e1017e02f8c49043909ee2ee85cf18a21a72116c95f13be25ac33889ca843b017c61a821d10fa054202fc94500be175c2ee86cb08e2173c1c6838f045a167c2c189610906088c6118fa30eee1a6c63c896c845b230c02f8471043a1494352838f071624f4250827b045a4e4c33082a7a7ce16ca13dc4a10b320a9c1c5838f0b22117404a93930cc231e413d890d110e1fe473c82fd85fa0bcc0f742a7871e0e2c6318c7512d909ee1c7838b268e4e4a116c38f0716318c63a882880bf11c410e88cb00be08b429f83a904f6271c470849312cd09ee2ee85cf0d3209ec46b82a7092218fc7aa427b93aa09ea1d4c9b91362234c24c887c84f730dc249849f138d08b62e785d70a7e193a0c7c035040d017e46585d70bba1b2c10e805f127a17742e786990a4a2eb42d98c9102aa07641ae823d06760e040dd820680bf24f45d687b3119624f42ee85d70d9611c410e838d1e7a3d6430a805f1ec609ec1108ec880bf0e3479e82110bae0e3c2f087490e9613b42d1850f052a0ea42418e2d106e08b402f87f5031e3a5a13dcc6f18e22d8c29285cf071e17843aa875d1ec23bfc39384d104f616547cd8c910b551ece49e8471124a1ecc4b3c38d07163c8479e83c51eb1249624d848f138d24068b19160919717742eb88cb0b3e24f42b385570d960874352852512021ddc2ee85cf004217841ae833f22821a740ec823d064633241c04901920215d4498490192a2249484e48cb8bae17743658471071e0e3424187770446308c63b4471843a1704238896711960efc4ea84b9120226444b64901877e175c2e7838d0716163c7d1864f187e316c5c348cb9256259c2ee85d708e21b2c10e86a5094a232c4d348ff871e0e2c1c884cb09a22fe2465c4a5127a123429285dd0b9e16cc42d885d1f0a3e1c4d58699119604d419e8fa3192205245eb48cb9052232c2cc879d120223fc48282f3226926ae8d78c76934f24f4238848d043a149435285b310b621844338f850f721ef44d38bf302ad269e49e841b091a26ac4e685990f3a4c3417989a71466268a4e6c9e1139a19b436c4967927a11c424685d70bba1b2c10e86a50b9e1ddc187803512ce2f7c0ab8c8308361a644d58c8d25e2257a4b3c96712792f861df89d5050d259e3bb85250bba173c5f08bdf12ce129434c88cb190a2f8a5efc38d18ce0e2c1df8bde97c312345fa84a517c2320a5fac7770bba173c34c8d2c850f0a1c626492586a6249220dcc530eee2d8a10ec21d0836241e5be84a51255232e01688cb091a20a44e585991da616c417988e32442217210ec907043a00840078bf5017e03fa585c333161531de2c58fa2920f08742dc893d0bba173c34c89071202241447f866d0a6a3da2483c21d005a272c2dc893d001e007405b88e3013e14d46b24829920e278a10ec41b026a11c492c85b9127a106c63b847117e61a945be85dd0bae1b2c6418b630b9e1a64246838d07160074187831f006a34b46468c5718ce2fc42fa89ab12be081c106821d216e30144148bd4935726ac9da89e29a5b2d8c6428c910b62324e2cc8950992321747c39224990b00d418f830f047a081a641cbf3091a12944c889b9137626f4187831f006a15dc2cc8ed3280e0d4c4ad899f190308f4059820498ef1de409a841b08e249625e5c33f0701106e2dc85dd0bae0e341c58c771796106c20c81c3038a31140a886cb067a4a8263cc38f07161644059845c98ef16e40aa4bbf847a2efa63ac697272d318e2ee85cf071e0e2c990845d08c631462c7869a91d7232c2cc8ed30b620bcc42e88c311d648844984bad975a3142630c1231b4d2eb624a8bac98b30cac89a4c538ae6232c09a8fa298a3271c24b88e09893123462248d991b216ca622c5a7071a005c1c7801d20821202620cc4111c212744dc4c418942126c4694a29945212549f94c37871a0e2c61b9165078a30e61e98ce6986f0e341c58f13105e3cda422c5ad108a218261ac1350ef2169c92c4c33a02e0dba618d37f10b930be1a49354985347448ba496d92da23aa613c38d002e0e3c00e85a70d76122c08a80ca98432eec4294c1f8d1644625dbc64d01092d8e2bb85751395264609a85911f45260e1c583910b1213a24b6c02d1295232e2bc857511fd225e1208945112e128446148978a6a3b24768845317fd05a648888571322474449e8169128a00742ee81e3223219845f98595069604d43bb8021002e1784461891f094240244a8810d06be16945db82df0646332470f416990ae446449e899123a245643848bf3069604d43bb925d06b60bb400e85dd03c60c8c12c8295071a)) (q (ReplayFast.packedGroup 6 0x219a007c5a9001e0552065c2e70af247c480b8020811f12842d9405f8b421e8a010c32913a1007626c9158802f0d8c3d3400f8752003c0a0893d071e0e2c01085730aee15d400b85a3126202cc63c84a508c2150434b8b7d1375005e2b98135001e0cec0a0893d00be0e3400b838f003a122c7d1841b0196409c01a8c8080430ea40078141127a017c0b4802112a214d48bb9363123d008602f800f0b720764222823d06ba04d4231833b004217843bc8c450b4e43041918fa317e6023c132845123bd05a60a0893d00be17742eb85cf071a0e3c2f08b6b091616542d385a30a6a236442d8f8508c625440b4891088a317742e784510d310a1e1ad828690530ba47ff48278b3243ba3e0c4a10ddb0d64a0845ef86be2f2a2f2cd8f161a3b622dcc35d047a3ef2231cc2712a2003c0a0893d08c616e46138c93171e216c7c2885d1f0e092c4a58e5910a6247c3cb89188b73003c0a0893d16c62f6c9ec45578b322f6228ccbcd1cad118e9ac800e8723093492e42b58f9a16b2007c141001e0542157c95f11510a1e1748db4801f0abc15a8135050e16347d18141001e24f45b18595091a32442d842b5855e16342ee85cf10ae1a748a042af826a0a1c2c68fa3001e050415785a30a82241a157c4a5001d09ee2bb93da845b41cc42e4169a1de2512007c00f121902f6384802d84b20ba4833400f80be0e3494c838b017a1034330838f001e4aec0168141127a251494282af0a4a252c2bb833523722362016c05f071a0e3c24080bd0d9a00b41c5838f0aae116c63181430bba173c34d833f028224f44c1889702d1003e495822d001e050449e85d70b9e31043278c36845b02f4007802d002e435a016c38f0716117413d8462801f00b405e805f071a003c1c5801d016a34d2016c0bd050e26442ca838f07164e4c330802d16fa14949428141127a08b424e88ca845b231c2dc88e2805b050449e8c27017a4a14143838f0716256c4de89bb0b3215dc19a802d11f64e4c4c886610f0e22a441f8577071a0e442d785250bde2c3c28c93ca817b050449e822d11c2179405e82b50dda070c76046ed8716179405e8f1f071a3ce41168cff078e1bb205ec1410bba173c34e86a1056a46dc1168857017a2df461182870a82168c47f40bd801e007405e897b1ab90ad62ee85cf0f820ad434e47c18bca08b41c6838b1e723c7c7aa83c50ddb26c44ad800f003a02e46ad88d28bcb08b402f86610bca1bbc41486ec8bcb198402f87c10dea08b42f247c1845a175c2e7824d0c9d1bb64ad89b10ce226e22f9c5351d7916ee0f38ec0845b17742e785f30d3a16ec02f838d0dda08b23d9c35d1f8d08b62ee85cf0d3a08b47af46eda532450215ac24d056917ce126864d056916ee0a08b8112790ea60a08150856b017c37b428780be0e3414393ae855f193415742878eee1de40a083a9050e2df449e85bb091a12944ad89bb056a26f22ddc777075217743d943a9895a12a41438b7d0eee26ec4ad85dd0b9e1a844d8867519190ad62cc940713710a1e2b2855d0bae0ea42dd828708221bb46fe82b4850f1f041d487770bba173c14384a90d350a1e14387c1071a0e2c60c8be108660e2c606838d182e303c2f9803500be18545f58c1b006e1b3c43a42878f8216ec06083a9091a14942ae8777028224f41c6838f07160a1c43e88bd08c2317c6278c7f012a0f1441348bd8bba173c375869a90fb0ea425287c0850f16ec1d487c101821234292855d0eee050449e838f071619842308095050e12cc8b789c0850f27541c7838b0f8215743308461012a16ec1d480c1091a14940a0893d071a0a1c413d16f11a51f063e0824d07521f0402f85dd0eee173c35085bb0de21bb618f830f0aca0c5c3bc814100be0e3420886ed0702150492e81af182a4e923e0c5dd0eee1ece2e786a1045a32322ddc56500be463a2dcc577066a14c63da87868753017c9d9418f863e063a10ec3cb07ca33920a0c05f117a16ea02fc141127a08740a6805f0752050449e821d0b0e04d44778fa30b720e341c58c5718ce31c41e0893680bf0ea40a0893d043a161c09a88ef1f46017c25b88e5133d0ea63d98353104e23bc0a0893d043a161c2dc86a50b821f0443e8531056a1c24482889f1f0a0ea429e892a920b0cac2dc87830cc210d44b0853f136123be0a0893d0b6e16e2472c05f071a005c007838b0dc60214143482791ca252a15ac2b517b9087602f821d028224f425a8bc9104e16e210ec8e512d6087458989ca917b17042dc421d917a23940a78141127a16e402f85dd0b9e003c1c5801d0b7a16dc05b89050d422e8c7d1821d0146462a10ec38b043a2ebc21a8ba4917b23940a78141127a16e402f800f003a25ac2de85b7016e22f4477890584962492477c9050bba173c1c586a111de2e8c33a80a1175e3e8a4b5c141127a12bc02f49378a7e267a492cc231f4623ae187831f006a0812472c141127a16e42db85bd00be1ddc7d1830d18461b847e843a98f3a166c49b421d8b7217042dc8ba7175216f42db8fa282830ea40a0821d0aea25ac4d1421d843a0ea647287b30b32050402f86a5075223ac42b8b63124923ae47287b302821a94475421d91ca1ecc2cc821d0b6125ae47287b30d4a16641a9879d12cf22d44afc83f27d9249698193e10f3923960a08b8091c34ea424b849d1361) (ReplayFast.packedGroup 6 0x23fe2c0839b1fa614fc2b484e289bb15f404f84dc8cff1a5c90e41e183c219fa3e6c49d0b65035e3e680d691f702cc10748ef911e1e9239dc7410e760c82472c52923d90bde19590bf06e103ee1a5859301f60bda1c5c3b3279508be0ec822f1f5e0e2c10248e383b2029c063913891c316841af87a487db13d41f648db8cc24ab2270c4e5234a138246cc5a50f45235e330826e91a712ac86f48938b4216143d2888f0f4d0b8e38882e31125232e36286c1064108060148053236a06320fbc1f704020c8a14dc29b052e3a2a463ce0f0532381245ec03111b522965da8846912f40f483c400f8112010400748918e463e5c98f488f8c563f4432a800290fb19543168320873f0e7c057845c90f3476c5c580950cc2446a43bcf9514c521d62ce910c90e31d3c1cb8748801f003c7224857801e4e52079c00f01e5197e007865e906b003c92447f3801e4c423dfc00f15c11e46007936a8eeb003c7fc4767801e4b7a0bdc00f02f51d8600788908eb7003c902472f801e4982396c00f25c11c6e00790f48da7003c512431d801e0c7235ac00f245919f6007902c8cf7003c8d04641801e19f231bc00f0d69187e007920a8c2b003c8bc4611801e19ea2f8c00f0e35179e0078fde8bc3003c85545dd801e415a2ebc00f2091173e00790208a63003c3c84003801e000a190c00f0bcd008e0078022858b0ce460042b9807e01a41fb83bd238e0e92149c5770b32478c2d782f3273909be2bb85990a6107ee0208dfe82e3037c87b415b9ea2138a089c11302b62bd43368af882b719d43378b3282272cd457d8671166d01563be87770bfa1a62028c03500a22fb45f7826f17790146821826d04e22f12027c8a506d90096149805118fa056c0278c6700a231f41e780250ef2183460286110b9201543a6829505721fcc31b4055809e319c0898c8f00a231f41e7803517e2309430a802509da41340df805500522e72089c04f18ce014463e877b0aca1de42b58113180a3f04028815b18f9044e089815b8eb6325a089c3cf0b9d014602885d71739014601280510c1a30140278c670c2a00d45f885f100520f4c30885c90c56323c0ad8c7100aa36cc8d14055806a2fc43be8777106620d43f1887710e219040f286cd0d9e1a6c6464051809e319c2eb8b9d07a600d45f88029192e18542f88639070a05643bb877900a2301402a8641064205c436682950226428c31b8c8d0fda1fd4398872d0fc6171c5ae866710e105c60278c6707a600d45f880290c2a17c43bc81fb058a1cd40b891a3206e40ca162c6370e622d0a0b8c1e50c720c841e9803517e200a430a85f1070a05643bb87350e5e468c41988350fc621ac43b81710cce19041338c8d0d9a3f720fdc7770ef22d743998b40822700d45f8877d0eee4b0c0f284d50eea315a028c025034e3092027c025058a31f40278051191241fc26b8be917aa071408b8b9c80a30b1463e804f00a2325c26a8300809f0b1463e8051192e00942eb8b9d009e044c64481fb17d214346d841fb822e2f5426c8300809f309463885d7173a07ec2ee8bb30bae2e740fd803517e2315c2fd803700a2325c01281a703823014644861f0bc210cc027887517721b4c23f8c8e8bc3014464b8025034e301430f81c1191207ec62b877d0eee178421a8c8d03fe1a8430283208bc300d45f885fb006e1ddc7e28b5510ea0794366866f0d3e32322eecc7118ae15b42ae809501a610dc22e8a228baf175c01241fb98ae00940fd8c8907be2e742ebc1bf18490b160288c970eb60a4e64481fb804a044e0e08c2480a301448768be90226322463e8025038a047c5ce4113a1da2fa4012805118fa044c5ce81ad180a185c02e81fb07c20f6c6388c5708da11342378c8f191a2ee432886cf042a46420fdc03517e200940898b9d035a30142f890ed17d2014463e876103f6325414a829302361fb45ea8fcf09be34e462b4113a1da2fa4028811f18f900960128c3d0226223c64b87590ebe32542ee8c7c822730f401a877b061e1ddc3bc831b19121efc3b1942718fa32542eb874a804b044c0128c8903563092012cc3d004a2e742f08113058a509a089c295187a00d45f88025173a00a418b87790636301416482c721da319c85187ed0fc637e40948c9518fa044c2878171224e17c464445e1823a2fa2012c0251849177601a877b061e1ddc18d88d72661175e2e488d720d9044e01a8bf104da09ac64a84d917a900962eb81c3191217740128c7d07b6439462b40258bba070c64481a9180a175c61e803517e20c5c18d84eb17aa40a43f087eb004a2fa4818800b007e315c1e28c67220a143416481128bbb070c64481a9180a175c61e803517e201a40328c6717d20f141e7887918ae31f43f687e32052135c5ea45d78bba175c0e18c888baf30f42eb803517e230f43bd830f0eee1de418d85e117aa0a2481487e10fd600943b18be9192a509c287906d0e8717243a445e1987a00ec275903100d22fa48958c668bbb06a460245d78ece31f22e7c62b0c21144625384290b3e1b24806851123d212043a1874501920ef2231c4bb0a721382225c14b09c61394022860b08960e92228c4cf203d106e007820b040e02247f543a998463e721c7c3b721f50e3618c830b05110e2e007860923410506005907a801f003c0a0893c84cb12849dd4169a426))) (q (q (ReplayFast.packedGroup 6 0xbac2b7894512b6167c1b48367145e0d2c2c288c709b214fc0a58a0b127a07fc88c48c78ade25144ad836906ce0ac4845895b06d215bc4a282d306e6250440f87b906ce161449e8a5b0cc21a5c4968b6513aa231a52dd1190add24f62b7893d02ad28be8ac856e94470a14178495b8ade0534490456fa1d2248452d895b141a28bc2b785d90ba2003400a8a230962193c04293908adf058c3bb833f02ca256c5068379064615bc2b3887314b616142e18a2309aa117252dc95b029e09345064a2f86fe2832513c4d50f1510060068015010a10042424a25934a25bc35589ac9447177c2e8914b048e1a7211cc16102c608e2506c16302be0cfc102837a9387125c25089c292cb058419d8379180a300c7d8470f8486406c46284a112c9171e38a870f0b8d274e0b2815f06820a22472c7d710ba2392159c709056526ce0b2815f21c124de1758936933705940af828b169a0a224cbc7310f75264e84b893292f716848fa496b8b421af24b4cfcb24e5240e4c9895691ff17442f182eb0e4d23f629a917691ef14bc39a876a91e7342471881171bcd23b61a7891a9133055c45f44dd8b3a474a1fac5770b5d0ace0758f8c844f1cd4707415786f60acc0ab80fd029d055e159816502be055c1a28723052107ce3b5889906e5055e4d981f306f6176400685e300360fd44b48997044e055c05a8903013a350429c874f13a61cd46a2422792f60b4c4cd81f307ea265c4b48227103a1edc15989b306f60584006801502ca057c00d8343245e0a4405c87090ed61dbc39a863913a6072c25d808525a214fc0aa43f593360cac4d982b303e625ec169816502be0fd44ab8f9f06e6263c40d881d0fae3e1c3db920d11e60d0c148870925261e0c3b785770cc2264c31c8087096a1be21fac99b0656486c40e87b710363e1c4d9897b056607cc61182d302c2003400a816502be13741a182910e124a4c3b5876f0aee1cd431c808703960214499853f07e913764cd832b243620743e8881b1f0e1f5c1a789b312f60b4c1bd8161001a00540af801b02ae02d426e9113241a23f447f808511ee072c03e93ad0c7225ac66244dd801a006c05a88ed0ea61374330911b12b9282e2ec85d102c2003400a815f010a193c0e549e386864faa4d9c2b3136614d404349b38b02149461185d1001a278c4d984bb09c60e94504c025238d26ce29785371365278e15985810a4a0dec006801b141215844f1895f01712826159837b001a006c96880b913c748bc0a743f58b0217640b08163002a007c2f1816502be167425d917f07ea21d428f874b0586416a159c1f312f60dec17841f3933625ec175837b029e308c16985d10bc607cc4a28727128a058c0b2815f121224544a3871106e6307440d83231f0e051c4f1902e83e70dec0aa900718460ac41598363129a0c5c8fc89330a7207cc6c2496b853e25aa4f0c36502c2058c8d4497b92f6266e1bd892092f70b9c4bd9383269a0584006801502be021420b840f08063a7c7508e491d0e3a942fd862100c214bc8928d3892f74e0c006801521cd25e62c98bfc92d70dbc44c876c918f266c4bc897b13650dee4f082ef0bc60dec1af835b0bb21d2c4b5816114120a6e505829b118e382214dc29f05363a1a505cead0536383a504c015271125ae4f0837b06b60c1c0b2815f05de0a2c144872301d61c244cb80fd12d527861bd89e1122a0d6c00f8015021a0d6c48d82d706be05841bb8e870bb23824755829f251a3ab24f0c9e106f61c24183934293c3277c4a349dd898e430a4bec71112f9275629f88d2896712cc91a437b93ba27541bd89df8e2224521bdc9d50ba2178c1bd87770e4e30724eec37b0eee251a4eac37b061e0bbc1c0437b86f6058c0b2833f13990dee4ea816302ca0dec4e649d593be275419c89690ba2178c393894b0672255419e88ed02be497c7878e8501d650224eac9d513bd27264f089dd0ce227224f0c6750cde270a4eac33d13aa27845044993932e19bc4c94a099a8e057c0f38e5493c7350c0f38e5293c3003400d80b493bf058c0b289cc93ab308c7d88ed713aa0dec9c149d586f6177c2e8869b001a00545db934c93a3058c0b2833b139b308c1914985930a1c444ee49cb8d2e0d249d149c78bbe17440b1815f265a1a6410649c1867600340b1815f0036092c8df93a2937b005400f810e9307260c48a49bb925a44d44a049b98d324e8a4d8c46b21a526ae4b291131385269e40d88798fae3e1c43c49a38276053a4cfc0251b09264696881432049260e499897b92da0c94170836f10323e140b0894d1282417c2cd929b12364444487872906c20b424b8c59f23a925b61a9894c92d7497c4794961801a006c7bf80a50171257e25885c292b7003400d80b523a24cb24a2c1350eee0d2c7d847498bb205842f18165058e0b341b18748927b04d43bb834b127a25147d8495180fa2c6a4a5c9550e2225a249ec135127925161b0824e927b0d6c19e8fb084730d8411c47418e822362117c36103b208d409a83470646097c130822f014e02b4011493783223ffa498c0a1013e296a495ca2f1412282c3368a0c924b249465c8e1702463692492c925195204746e449258232045c66e491f810e289a3c4cb8527ba1e2448ccb2519c92446190887d0c461062486c3392541241e0088007016d24162d183b32385) (ReplayFast.packedGroup 6 0xab42bd820d241e0cac4dd420d93be1e0c496866101660832156c32b06e2206c7c390e905ee48643308709041a050c05989b3130a44d44be4201816a091c0aa82950abe02d40f28b8102c2058c163837f037e23fc17581c1029e04d41a38921059208047d882ad0562167c5c3898284032e746028a5b191232542f6861704010b263bc83631f610b1e0b08015003e05943708363058e0b243a2810e8dc3178c2e885df0bb22dac2af80b517021b2c370814d124247a434c820d0286274c3938f8d13051b862ef85d90abe1b2c2f185d116d602d45c090e912420df48f489c68db704d41a38fb08abf092405a455d81661a3c10644db8aba157c7d8428b8b021f9205ac8bf05160df41bc8b81001a006c26d86db1f6204d405a88f117611b6e4a989750bbe1744126869b262a25ca26dc5e30ba2177c2ec8b6b05160de41be8b81128e24248a2892d09b624f47d88565004a1294868824d0d95136e484800d003604d405a88e7013a2ec2145c7c7117e242449c89211702093c36d85870bc617442ef85d916d64ddc145896d06e220647c286e1095e170c487894d128e451449691e90d4a1e742cd89b685172e0412785e30ba2177c2ec8b6b002a0a2c35084da8db743a449044db8b4e1aec2578c4301223f5c26d86ee85171aec93e42218e2248620abc1570516088445f428b86ca2532110cb81049e1b6c387894d26ee0d341b8881b1f0e1b6c18b86bb0442251c09a88b912ba15ec145894b252522e67cf892c8e1f26a44ac89ad12de1aec8a282211341055e0ab89208dc3167c0aa415782ae1b6c1278b8126ee0d341b8881b1f0e20647c28317026a17642e889471212444c49684290952088435286e10dca1e749c993910b2a0ae483b4221a3d205520abcb81128e088410f836104862e049bb834d06e2206c7c3830702ae1c3c46288b911be19bc464470f8e1e47a448141579356055c89a866f12b9240e12180308e1f090c5c0937706e2206c7c385770b324ca438788351336240a41ac4a1280d0a2e0068163002a05940af801b068620d4145834d249d26de29c8932933715dc1b888191f0a39749de8599139e12344e1849d0f3a10a44db86a5257522e60b2815f0512266c07e88b8841b058c0af83470419232622a88c8970f12ec29c85209703029445f4b7d82ee4bc25bcc193019208ca5b1c731212e14bc7304b5da43a19847ec4283850609fa5aac25f22852d062e483a4966f471c7fd4b35897a144a599c23f1f5d2c9659283d3079a17047ac4b259e8a0f9458dc5c11e792c4e1a593b8961f17fc2fe878a8fcb14fc25b85c28da310e42fa816f0fca1b42472c8e523012c366e5811719bd16ee2dd8d3e8adf16a446645638ac615ba259c589096507de01a81f6873f16441cf48918b16224257dc3d1164920be1eb882e95f30b5c82f44dd8b0213724eac58113a921d629c887490530cec96a469186b620a2231c58108c505c602081708b1f163c348431d86260c720c7c30f031d2b86341922894c700d45bc4a5b806a2fc2134c32d04d122ce16c88b28e5f02b43974a2f8eee4a0a2e5c7770b950a763b9829c8ec3168c3b04a0d86a2455a32fc75b0cbd276e19689da85ab0c9416a479186c61e42505c2df1cb5274616f9250939704d4962472d866a481a0c2c35b03090c7e1b1872c863b0c7c18e49bd8736407a4d8c5a50e761e924c9c5a5131f0cfc1af88ee92ef12ec4b0c53b071523be477901292b71ddc9b8488583b222124abcc330b5d0b460b082d0928b14d4137493d82c605943bc835f0645218e3bb8862924f025405991d911e91e268c289768e9301f42498d0286cf251c496891b14c615ec932881a850b0d94191415782ca057c3c193290e1215ec145897c82a727441bd40a5814a1ddc1b3834902ae3ec40a9824713a1055e14283670692177c2ec8161002a007c0af801b02ae0ddc1bc835d06b64b9450689cb0db61b2c85b810d0e9249d449e8e37023237ba3a4c35d121d0a16052815706be0a122b7c56908ea14721b3c00d00360d9c05a894502ae0de41bd436782ae02945068379050b25140a8415782aa02962c2856f128a0d2c1428f7f12c2052c8ac9119014a0d844ab81570db6137c37486eb06ce06fc3a484010b851d2600a859d20d61d221b3c5d9002a13642e184230b3a0ef43c48926814b15bc1a58285014a16147bf911922b225840a5895b128a0d9c0ab86eb09b22f424abc6e102ad0d9e1b485d90bc60d9c3a5894d12ae24244968733014235b24abc98f12ae02841218d46850b256c2b78945050a231e4a0836106ca231c4a687331235225e1d98896918f0d944a6836506c20b9c1b988191f0a007c00a810d0bc617643a5834d0ba200343cc89930d4a3b7410f90fb0766193c04289270c7e01f46874285928215bc46391190cc2256c4a2836305ce168436d8369145e0d341a5858506e6207c3dc82850d4a1b6424684990b86243c4d880cf125a455c8e889089363363c99e8bfe850b0b9c36d836902c224f4178828502964cf42f2890e927b05847488f0d1b22085448748c792b615bc4a2834d05ce25041b988191f0a231c394890f225e2532463c95b06d215bc4a282e712820d9c2ef85d90d9604d42c2877702c2231c16689bd0a7225342ce86db121e1aac8f489b1125a126477c48c78ade25144ad836906ce)) (q (ReplayFast.packedGroup 6 0x25247bf91592232136438c897902be1aec9918fd70c62024202fc4330a720fac2e085a10b0e04d429289d507060e142bd86bb00be1e9c394830706c60b8c90485db0fba3c64318830f0e9e11dc50c86fb09d203f448b47dd89ae0e9402293ea87d70fac4a147bf8a4a14e43c4c78912691eee330870916251e4617391eb13b24b3a1f5c9d5125212441c18385118201f431f91eb07d6205c41043b186ca0ec23c4c35307120e142cd8731109e425a30ac39b0c2a1c2492393f90cc226d48124783829a23a23bac34b07611d9e1c1838724f615f44df47618cc22c4a010c2e700411d7e2c388d28eb7227495d473b80d2007a397c66124ad1c6e2c1895e8e1f19b45c546e18672412a36dc24902ee19240e846b5810e288232fc7090edd013e1a9877303aa0c9c027464183b20c2412f82071666010c00f458f8b1a051c27441e188520d2c2c780fb026a162c3bb8571166a0b240f084bf004609cc94092c10776007a31bd2cd250d155e2bd85568c3f129c80e4617866e3f6230ac58924be3e4407588a92556448a308c06f1fe917d62c287928be3162c29845ed847632c22f5c5771cde395a2f3c36104820bb48a745e386b6090477d914d03220c643949353046117861a9832b27d215dc1b7875f0eca399c9e045df8aea155a2ecc4a720ed174627984ef1c29173e48f8b2c8b97049c65140b58cda02d22e2c59f094e43e22b7c4a122e1159e70a8e1d09de38622b2c655264d157e30286570045003600688ee8abb00344c74531801a264a26dc00d1361003e006800e896f003443e445b801a232a20dc00d0e75103e00689108803003444743b1801a224a117c00d045d0df6006841a86f700342e240f3801a03ca1b3c00d0cbd0c86006923a863f00343df4315801a172a187c00d0bd50b460068790859300343ba42c7801a1d9a0bdc00d02f50b060068760856300343ad4297801a1cba144c00d063d09ce006871a84e3003435a4239801a28ba106c00d0c81058e006863682c3003430f415f801a18520abc00d0c21054e00685f0828f00342f340a5801a178202ec00d0b9d01460068530800700340014023801a0c8200fc00d0045006e02e90a4802b0b043c7400d801a0544028815f02c622641a382050286003400a801f02aa49746128dc7021a1b6c708837702323aba006cb8100a22264006801b029a270200dc92100360034028889921d20d1c2ae93a30cc208344a380a51f2a051a052d329207615ec4be401b801a014444c816302be1f74330868f00360bac1b382ef1241006e0b1805111323e9400d90b713a5003602888990ba20584006801f0bc6057c11c828902ae071c052872701fe053c19d83772746271c0a984db04e102960b0815f00a2055c0e3889904720a2487480a482af014444c8239051243a40ab8273014b0bbc052428980a2177c2e88347016626e2139c5d10bc61c9c028823902ae2264006801f003602dc87480ff0b06029419d83772746054c138c459076108e6028889902c6057c11c415780a222642ec85d102c2058c0af81c90c9e105c2078403082a055c11cc239040a0d1c0a741578ba201440af88990bbe058c0ab8271265a1a646be42718ba2178c39380511132003400f80b327ed055e2ec85d100a2057c44c85df02c6178c3ee89d30d32050c87480a5121a2dac0ab420d9242168402889e11132177c2ec85d102c6178c0af90e9026a0d1c2c38b6b2746081410685c304e21aec20042718592168402885d902c2058c2f1815f038e072c17886df0f4614e4438420d80a205840068163002a057c00d84b7096a021405c81cb0dce081a052c8cf014a23d413889a5119e02944d488f500a2058c0af820d266e3e943ee89a10cc2249a138c789135108e6028816302be42cc1bd421f8a6a4062100c3150ace1e9a0abc5df0bb2302c83b4145a2c224047ac83df1a0502d62bd82f680a302d402882451242051405a805102ae08fc10f82011299087e195896d06e2206c7c3892d22262422100c157261a20647c28051016a1afc25490e90402087c11c89330f76397439482d1123508e609a842925762822100c42923d208e48f38939123624cc39c93c080a301440abcb81128d014645f805102ae05141008157016a09044d24201816a08ec1208959135a05962cc883482af15bc028414786e64c34170898680a301440a2c1150169014645e80b504762e0410080b50422177c2e881610d3601440df81c1028a009452d8c05191a2e7464483bf0bea014c0c586d5095631c20a2c1451242231c45f4145841a00340b1801500361fcc48489471242250448a896d04e501465c08201041a04d42e885df0d3602d42ec800d02c600542f1816502be006c0ab80510da61fcc0a281470e4e0a246e78f0f1cca3544785827103ce2552144c2e71241014618785d10bbe1a6c6468a5b004a15b42b2820d0b0e05940af89091392079c2588bb30b86116c0a184d50512014448a420da1d223d44ac89a5119e21544d44201848202d605a82470402157c05a8b81052e08344c542979702157c14b85df0bb21b2c10080b50bc6083451289ad0e9639a2156c53923b90a5e100855f016a2e041068297040202d4123898a852f2e0405a855f040208344908015003e0dfc1be893d12ca043461d829717cd08364a390e911da0cac1b8881b1f0e) (ReplayFast.packedGroup 6 0x2cc92284cf1fd921167c38771265240ec2a58268908708fc442483b86aa0a8a3ddc0b30e79165661283228aaf0cc4519425b84b6055214bc0b3179d096e12d89fb0f7600c212dc7bb0aae05448d789fb15ba2b6c56f825b048e2b6c2508577108629e42ca83350cde404c3528f8a84b712841af87790aee0cf49f6885d10c23e1c3dc898d10a629e454f817305de1f947d28323040e096c330923f052d1f96926838d0e12050c9b687808f77155c97c8ade8aaf155c56c47458d7e16e22abc83b02a227ec3a287bb15ba076411e859915b6155c250885b10ba3e147c387e505e60cc43cd8a9f121a0ba441c47e5a26a2d7456747bb95ba15dc3dd45578aee16642ab85b1091a128424e8b5f11f62d623ddca8d0f822b6a3a2c83b02a227ec12587e5110a2b742cc8acf0aae216c7c287451cb22ab23a2c24b0e8a1eea3f2c151107616644fd8a8d06b2360c56785df10b63e143cd883904961f92162c1731f4a050c162483b90762b62421ca79106a2b6a41dc1510b322b7453c87bb0a6a15dc2d7917710ba2ab47c382e904b2419c384827a90731ccc55648218cc212ca3f2c7970f772b7454f85350aee0fd23dac287279a1a42320c20d0c811eae2c9868c8f4f02544bc427189364aca0c0c33b072e0ba4138818124991c7e193821e87eb1ed4429436f9032216c44f836f07ea1d949b946978b261a5c7d684290166491426f84608cff177489c465b83b208ec33f4133986247fa02fc1330276017c0a8423991b21d0411c430d8b4a12ec2c587770f163f4438f8307061a136c32d87a68f131b0426d475b867e0c7a3abc58b00ba1e2a3a2c2e912191cf6214921e8b570d8c39e87a88aab13044b142398ef21e9c1008307047215c432b8fd08a5b0d447d444f98eae1e12099c1330a5910f6292838502b641e21c4c59b252d0e1e22585708707129492b400f8976241421492d1001e409217fc3b30f3a1e6c35287290eb50b8e05480af003d057e2ff85fd162504ce29a815f026614b417189350aee16643b98389070e1eac17f91e30e5215dc2d78861107a0e0a1c2c58d097613e21c1c383070a23047db8929060712ec3a242e382be0b8c49a42f9a50a0552171c1330a5a16643b988e91292065c48b82e512b624bc18182e301d60be2181c49711810be62ba838307120e1c2d5885b10ba1554402884105f20c0c21e87bb04ed1e0e70085228e8b14ec83c443f92f2164c7cb8b12832f03f444889788267057c4748133129210fc4748593032e14c44a744f98a76139221fc15f126910b62c98782826724d44a788c10a5a10b44918133094213e448b857707060e1c917809527da21744208f87087e2634497920f121513e62bb8c20885b14b409a82e70ef215dc132842d103620744108f870f6e20fc99485b30cc2123424b84f9238e271227ccfd70d761ca437786390ed910b619585a524360dbc1a687a50e8a49fc4ca42e38aea0e0c1c382e312f1057e0af88e8859715dc4b4885282bf14b427c815f032f017c0aa415f820e04042cb8383070e0cf4460891d0b1a065c0a582cb125e15d424b815f0b5e028442e8789121621040a381db087a1984123820a8597163419e819702960e0c1c282cb0b6621843c4883d028e3edc216921f12510b2e246849d137a24a20cbc3690b2e02540af892f016602a4057890b032e12343f284a1093a25244a18929066a4be4214925711ae253a0cbc35b07120e142d9885b10920bb46b3872905960b3412f8197003d1e261c4838510b621246b3872905da45720afc383070e15d424b815e89f314b41c283890b2e13e47e4885f0b5e15dc3c48949070a0e242cb84f91f92217c2d985af0aea1f9240bc7090f7f1cc43df47e5925e248c94288c10942250a3c4c52d0b2e0e141c484f9242621422aec58b0ab91e0e2d3855c8a5b017c49d42e3812a057e422843e82674be44a1405f80be248c099894f00a20b8c4ea893512521e0c4a488c10a5a15fc97c8943093e1e240af892f10f220e23dfc2e50ed504ce02f89230f06017c49187bf10762754497852f02661cc42cd8389070a13dc426883d1292230494289431252127c3f24133826615fc40b852b125120ee099857d0f7e14bc40bc77307120e141c3859b0e62212a3dfc93505c714e4171430f87720212171c30f05c6017c4ea853713390b8e02f88d100be2754171899c861f053418745db895e1372187c7bf0bb6275418788c1125215f41c18387013e205c21f430f93aa23e418788ba902f210c41d87e58a6e057a3dfc48d09b91e261c1838716951d9e0e6837f0395176e4ea91dd0ece26ba2ecd2bd0c9d0ace7c387d71f320acc7c8405f93aa24a402f84290bb21704292859f06d2176c0a781350f7e1e244a78779022a49e493f84cb060e4faa2edc5d90b82250c31f85db093e230202fc05f125d176602f91dd11aa14dc2ec47dd8b3a2e1a3dfc59f23ea10a4253858313aa0e0c1c280250a0215c48ad85c51e32130435f82b1256e18045928cf88ecf0c3c46a45db87060e1479e8f21215a3d622ecc05f13aa26bc171c07d07060e1417143eba22a17621f4c3a508c5017e1f4858100be437a1f4c4af07d50c3e1c1838500fa14dc171cd091e4e44b47a0405f8f7e253c02f88e913aa24a446084930ecd057e1c1838500fa0fa202fc5a108660fac35e85c100be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c05c803905050ed602780dd001a45640048979048a05343394283876a2b62004c283091a013c00680dd0b26450433c91590d1a4a140a68135067e1ddc126925d0012006432c869307de15043ad864d0d6e1bda004c04f01ba0cfc006824d24ba0a0c2468593228219e434291590d1a04d43bb89fb12f2137c07084d907de0ddc19181e32466002400880cd038a021438c840f0ded0fbe19f824d24ba17bc3a68ea70c8a1d6a1dac3b520a50a0e02780dd001a45642c9914107de0cfc33f933305060914942868d003219e40a681350eee4974349808b017200e43a485f315b11d2612285410eb61934395c195039517ce12286790be6072c375c1950eb519fe06e804f001a4a142c9868d07de0064991914122b2053409a86590cfd0ed62a084d5076a1d6a33fc33f0eee093492e867f0d270ddc1778e408cff0cfc126925d0cf217bc3a6867f0a8202fc3ad864d04fe08dc0e8862f1b5e1bda1f7c04f12f203748ac814d07de19ce26c867315b119fe75386e71d9117ce37385f287df0374027800d22b2164c8a0814d0dd6136456c85351ea5003606e814d13f600c433f804f01ba0cfc006925d029a0fbc027842d01b91a2e361805c82f7045c6e7400d809e03742c991410cc227ec0a68031048200340bd867f89422b6a006c0dd009e164c1bc800c8ce714d476843ef95b24fb442d8f8527aa2b7a07ac0f50cfe051a0bdd3d315b62a348048ade801b0cfc2d3800c81bb013c0aa858507de3dfc06e868b183e1e2c25a8b9f0b3e473c0bd866ba612103206ec14f157605541f7804f1efe45642cf84af0b0a170c173866b13f6275426c8979012a4c8c86b80dd0ce647cc40f87cb159e224c562467396021d2457f466b895e16142cf85c3223219e48ac834b1efe25ac35d8fd7062a18c4242925b09b225e21f7c14f157605541f7804f0cd6167c4fd91eb103e1ee40f088388cd710a4253859f026a1ddc8ac84d117a10fbe56d89fb02aa2aec56789d505ce0dcc40f87cb107a1ee456284990c7e14dc5b2807d111e10ec1f7417b885240ac0bd4667895a3fea30ac5350195171e056801e83df028433881ee8a231a4c3408022873f18f433586dc857b1a9c33286d8853b3ef415e87032561095e16e88a083d31ebc40941318aee16c47e5911281e703cc050809f14ad03ce580809d14cd02be11e86bf095e1f6c37b404f95ba27ec30a825b009e04c40f4825714f203746bf881b0fae4834522825b0b3e18544fd804f026207a412b8a7901ba35fc40d8f87026a0a7456d916b0d7e02bc33080f2815f171409a8429094e160c88d9257015e009417bc8511c0103ce2e280c7019204d42538583207611543848a9f240603cc42880351c010a76214859f01ba35fc40f87cb0b06477429f80250ae2131c7f68095111e2b1212bca7923d6206c3eb8257241a291212bc1350b421de42c184a708521b242888571073e21420f4c9fb0c2a04c453c8f9f159d04c612d8615009e04c40f490e8842f1dec80241e9816604d42c1859f094e07a474082c9041f1dec59a41e9a48a238c8f480c9028d04c630a825b009e04541b48131029e04544fd8acf0d7e12bc06e832b06e2207c3e58347047e15ec17b866116661bcc04a88930c9a2b12098cacf01ba0cac1b8881b1f0e44d456d40dd86a62b7a027c61504b6221c42585c7151a21f425a836914f20374027814e81bb10a4107809510422832027c1d513f63ff440d87f910321ff47c284290b3e0d4425a832b108a02548e58a0d03d21a94333867302b2085c56f8ac50f3a1e6414e936900fa14dc3c882e70a861544395880102620374027822104ad21160ea8ffd10360d442c191cf245e19844228a9e90fb160c1b4814f026a21f22e3c84b110e185412d8a8d0b8e2b6c522888514f23ff440d87f903aa19bc44d88451179212e12d88870c2a212c4ea802490970da40a784290b3e212a2e3c9a71ff9017e02f85c68e1b017c38647b180be1ec2409c05f102521ae02f886a9003017c40047ad80be1eb23d7c05f0f5d221e30a888711222b3c2bd888527160bda448c3691346224245ec095245e2a7a448c885159e29142bd82f70cc2486438482210c6e2a7a443c61515b62214195837110363e1c89a8ace910b0d445464615910a1854448472d896a1afc8ee85c507fe1bda347d107021d1856396825b110e291430a84b50d1e00942c189fb0b3e477453c91d70cc22e7c45cc40d0a27131c289468f8d1e12d42c191dd1172103426b84d524290fae1f591ca910f291444388bd15b522fe31f876c917b27ec42a88b914f222ee17788289173461454f488784b6291439689fb117221e4443883993aa20e245cc25b13aa096c2a386a50e5a27ec5228adb158a127c31f887922a120e65468adb15be2b1435592b487d74c1c9e383ea8e5b2b3c45c825b148a1cb44fd92db0fbe22ac12284af0d7e424c37a47db905206bc2dc472d959e27ec97c84af25b61f7c45587db0ff61f547c2809f151a2b7c3968fab06b229e454f91d9049619843cb86f510724a7a45cc9fb148a2b6c99b8ace9133092c97e472d83aa1cb2449c07d16d92246442814e911f01f49824615896214fc30a488584b6053455d487d8852167c3bc8571085212d44bd9279098e3fb2438c36324fd214650c84bf04e5213e2e08d08909b1704793484b826a) (ReplayFast.packedGroup 6 0x14ec056c3b30b4617cc83c819d062a191c0e54077876649dc03b80810106104c00f85f301be10f47684077a51e050c21e853b1da1003648a85a902a2308c0128789001a23d47648469251500362d481510f8e1e243d580250676245492e8c2301b644ec3b3800d263201dc232928a801b1eac012833b24ba44ec9478143069a00341c083112286171c1dc80778be623a487d400d867649741bb800d035e3f5447c86f121f6004c0fc8750801b0ddc0a48143015a0cec92e81f50c9219140dd88e71182003403b8900869b4a3c0a48143015a168c24687ab004a0cec92e913b08d6438c24587db0b66216c42e8f851f0e22241c086db069a0e9427487270baa4e1c0e786390cbe16643ce927511d9197e32f82e505be2c9a444c33b251e0524012846b21c649741698377111206bc9ba90f10de12226246928f0292050c01281f50c7238f432f47db8a4a112a32fc5350b66217c27487b70cbd07d60fa81ca8ecf212c16080390ecd1e2648a81778b5212e40bb4767a5d20212006c33b001a081a37fc0150a211b2e32480228cab195431186df0d9505de5148ec881b7245406d87c702ee0cec371d25d0cf505de06d92b701b61f1c19d8915184611e42d481770702054418b928a82ef036c3e3833b122a11fc239817711fe188c0dd864b06ce077432686ca82ef036c3e3833b122a4974611847908e6168c0bb81bb0dc64be436f86490562063c10484c1210e15c47c9857311ae136a371c1770c461f1c06d833b122a49742398a290c9e240c8438f9309b7378c71681171a0505de06d87c70676245492e8d33184611fc23985a3039605dc1b384db0df20ac41bb8f9303ee1c0c84d44dba12a136a33dcf9312ed136e23f85a311123e4c84d4483831e0cec918838083bb077492a436786be1e2206dc5a901b60542105c35b042d036e10589150f8e036c37186df109607140de8e6a81b7120c10586b7122a168c61184db006a080c0bb86f906ce119c26080da89b7120c3e3833b122a497410586b718464c6c26d820d03f21dec0a4814306ee0c8c37f8f9689b7063c44886f8890724541058c23058212b4233802525150b063ed8d8e841724542d18c2309b641a410586230d96193c3be842f0766120c24687668417136c84a90690f8e245419d85a924ba2224105888b067649742d187772232164c101867b096e072c48d82c1207a14ec98c85229117245426d89171846222c0c787668417168c94790950676497444490690416446425b897922b21364886420ba0d20cec44588c9041606e49f8476791223b2226dc7c706be1b0426d89150b52245c3b3864b09723b223b3c7c7122a408c2d1835f0d82245c26d81770b5223543b388a31d9225dc25c476782921de43b38ec9123712e423380810d1a171a48bc4a1092e2b4a46ac9150ef2308c44888d4922b091c3e3489188ce4a2a130c5a308f222420ccc19904c22732117c23d177e06641174911a6f64ec2422c23d03b20cec42240ab977e064c05546418b460d740ec833b118a15c448780c908f209cc32085b8921f168c2228bbf0d8e4dd486685228c834d7c485426184c2066c320490b9fca4bfc291415b8976056c83c49098eee162c6c249038bfa4cba480c31901d2177247fc53b084123d624e84970b5223d456148fb8b9a3ed247cd0611fce18bc87d48e98a4a1ca447448f59b060542478c173071a3e92477c4bb232e23bc04248e991e2166447493990f3523a645888b51f0e20fc4748b150b6523c63c585b310ba3e1c47488ec8f27416426f879291df0194034908e91db2a4c8a38a8291d34dec1408aeb228e2a9a473c5a3076e1194460857091bf0ecc7f448d98b8e050c0848b5489cb072ca098fe682b7056c27248d7892e127429a878b22ee2cf2422cbcf108a081a46ac7db1b2d2346a058ce328023c1a0bdc17b1c3d01b60368063039d172e8578dbb0252172a418c5c91061233e66a81211965232e01292e68fd304dc3f448c99c0e0822409c173249a3e9234cc90721ad07d62d18135029207d413f88c50de2119c2b845658c12082c2b286988ac7460c36542c18b460b042b1868d1026120a463c11d1c5918261058609040923162b5936706450e2e2b692bb0049024e00f85c701250c3e1c5830f27952306260936724da008a13ac25301e209d23a0c3e707b6339a362c6c50e8122f624a86ec9137169435e48918d1a09ca443c559242122161a092168f832b4c54587c115ad21f621484a90901212e7648d8f01a2335a422c043201d20e601f90588d1b04dc6cf40ab8d1a02ac00f42858ef20764142482182323c1a409c3b90b8d200617382df05ca2c8234ad17f1ea20e12341c6950d06008a346c68d003d1ff60ec823b04091f6e91b8ec881af035c2d947af9bc638b408c8efe8f2345944178c391e251e2e24e849716ad1d267838e1f023e338a373cfc51cc91a4e1368e7c8d1b177488f467f83b208ec15f4673807625e215fc347057d17ce87193ca8bdf15d42bb819715a9171e05385c68bd7097c43143fd80d20ff2207c1d9047e081210dce0104350fbe4f885eb13e50ed61068b7d06cd0bfe25682fe811716a40454283904e12844b3408b80120542006c6e70ecd002606e804f001a4a142c9868d076a0064991810f22b2450419f80092666050c1228679029a04d43bb925d0d26)) (q (ReplayFast.packedGroup 6 0x6b62998acc82ef0cdc1988a3c815b19b43388a7e800714d400180ad091e125c4fb40ad8f8e02b42f887770aea16cc42e8841018a1eac88c866102ee19ec2128443140602845404177818a44642ba817722b219842d9885d10820a0439487770cf60244212889d088613643d341778b66217442081770f8e02b488c86610f5615d42c981350eee3614212844313de028453741778b66217442087c7067e15d400686e301762ec42c5890911b63f42056c535015a000c51485b30b5212e400685f102ee1b8405d8d5c82ef168c00680910e7d02b60018a290b6621843e585f1015a00342ba8ac9069a29f403e92f4815b000c51485a9097200342f885750dda02b405d86e31ab902b62ba86ed001a02443a2834c81231ddc33d84310b1604d424183b70772017421f40038f8e0cfc0bb80910a4a0934256858b09763f4483c86790802000c32186f6812306b424b8177095a0ecc2d185f10eee15d43e3935927a216bc42e87d7091602b435289ef271e49dc95d929901220a0409a856900d6086a245c5f1035a125c50141ad82ee12b43e38c6f035a14942c584bb12ee120c245875a835b05dc25686f082ef05dc24a849713fd05de0bb800d035a1c823a2c5750b3216c42d1875114dd05de2f88745092e05da3a2c5350e891d4633880a10e4e0a9a3a2c5f10b6600341d985a30e7f15d443087b914062ba439f8a8085fb19c405082fc8e7f102433880a10e4f1a940dc47218aea16642d8885d0fae1bfc3768a6f026628ea37fca7d23ee2922378c53b1ea51b8e371809f0142293a371d1a713cd1b8649889eb0146283a2f8c5f10f8d1b6e02487928d2b1e2c51540938bba024a007c53b001d112e2b4844a8cf704d4945436786ce44c213ac32f04e919ce1ad86e085770aec9ba465f801a022a1fbc3f7225917b60ec85ec8c830d8449b462f847a24322f9c5a32649112e2ad844a8b2b0b7c47b41dda4ee077431588968acb0d441a98a948ac71c243b082688a3315dc1958956866b0cd433a8944891741e435b87471f2649da21fc147087d06b609a81ac888b04c488986750a9e392a21ec0a111250d161a287210f19102633886d887df0c9c45042c58a6a07d62cc8518837321748b68860835b44648ac85930c0a120c34e4183945a28c43558a1082ff060c023804312f102ae01c867280ef07246bc81ce801b16a43e38077047a0cec1ae8381001a0d7411e81d9067602aa006c077001a1f1c2d4823d06760d740dc8380801b1f1c03b800d067608f492e400d8f8e01dc2d491af047a0cec1ae838103b207d406380c902a200344e5817f0fe606b4012400d8f8e01dc2d48151022a46bc006867f058a280c1f78a0083eb1f1c2d48d1b00ee1f1c19d81d9047a0d741c085a9235e2efc22286c703424bc43fe815103ea05240a18d691f2d06660ec819884c309849b140778f8e01dc12584090f2e4d6400692f9140215dc29a80e31405102629a800d00ee1f1c9ac92f908124f442d7885d1f0e0afa204c0c51b06397a15fc9f1228e280207ac6270a39038e8bb89f2815b42741ac89ee810715d445e40818d56220203bc0770f8e0cec123925d1f2625dc21e40778b5205442d487c71a3610f41d985a30676091c92e813501020e0418982bf097614ec2c6851d090602b43ad840125b2020c204807722fd02b625d83b30b4614ec28e858d120a1a540a1856481031f1c1bb843d0f8e091c09a85a91a360ecc2d1833b24ba12ec29d858d12ee47ec28e848301c602043ad91190802218c96c81f7015a07e403b814a810312ec21e83b30b4614ec28e8977033a47ec2c687c7048e04d4482800d21e61a540c7814301ea4a2c10480810376108423385e513dd120e3be9262887b232c3c4434d93fe27bc3768a02862b1cfc9b241dd8766211c0ee43019fee47f4103427982be193a0eec3b30b4649dc46f903d0ac505de51a8495146100363e3833b001a20a41ae85a902ee06e60a8874523de07640d08193081e4bc42e3935f041905de0bb87c7001a20a41ae823d03b20cec2d480aba6ba02ac0a8924501661ff401a87e904e502ae19d823d03b24d7442c835d088a2efc055862f03424d7c0ee8022835b168c414835d047a076419d848304f205fc10282730292130c29d90f282ef00340d680c9022a1f1c11e8c2310520cec2d4925d05de054433f82c502ee06e404292f10ffa35a48438384858b0cec0ec835d118a1ddc2c982c510c505de3e3800d06ba0cec0ec81ad0b52054433f827326be08f4611925d10520bbc46280c9022a168c0bb83b3062a16e40ca81a1035e4bfc48592f10646322464b81f51ad20c0218ac3b308e60b2432588fe82ef00343e3823d02ed0b16700864083eb1ddc88c85930dfd06b63e3800d022a08f4611882906ba076419d85ed05de23140d683b3121e16520d6c7c7001a2efc414823d035a16a425c884a81b736340688cd4801b036c3e3800d0676091c371400d9196003206dc00d120a232a03bc08108263f8c187400d8b52054448a87c70676003417793f10589003648a80db001a41d403b4083a2320ecc2d1833b0be641e4056819d01c60c540fb864706ee073a03bc00d0f8e0cec48a925d0cf616a40a887c701b624540069277102a0ecc2b4855b086210bc03b81f50102020c2048413003e17cc06f917e83eb446419d928f0406) (ReplayFast.packedGroup 6 0x314006817926f6038e8ac91190cf21a140cb817f01c505e60218445058a2aaa0a9c2ed0bc504262cc8353043d03e617787b281c709141ae805d0dd61ae432281cb046608c4031908103be051c4bc40438b52010c0aa40d594fa19d4573404381c6125c001804306ca169400685a90d7a03e406a80ad0a6a4a8c15340f9892e14d453e85b3014221741c287d715ce060c37f40e38086000c2d481550b4a003435e89ff092a4fb442e87d71f0e4e3c0c1916681ab060c0a8404380861024021800d0aea16a442e886110821f2c3dc80e3092e1f1c07c8a8101aa2ba207cc0e3092e21843dc87cb10ba210402185750b5203e406a8003001a038c062833d092e15d40fa82ed0f6503e6001800d00862174062813506ba16647c3885b1f0a15d420085350eee164c8bb81091561038e42e8f870fae216c7c2800d0aea000c9e8938f0a6a280c07c9167026a038c1ae87770b26042612082ed0322178c18a810902be01dc13980ab038e05f40bc817e80ef06443cf8cb102a601dc887415f8b460bb4120815f08d211cc2b885150bcd057e0c88cb102be443a06ac0a10ce2110c06a86d9084a0304352881480ef1d1c0c88cb104664cfc18e90db0216143c28d8607083201da0afc1910b4608cc99f84672021054e58986c302a6008c0af823680870d142d4804302a903e64fa93d113da280c1a9871e8087217c3db885d1f0e03140068003048a0cf407c848d092e14d48b386bf0dee456499986390e12010a07cc0c50006091442f87d110ba3e1c420885b1f0a04d4006857501f2164c8a08661087a1114238827b150111c62c991410cc204d4006857504f607d629a81f4888b03140018245030910f629a8a03030a038a07cc00d0aea10fc8b385350b3203e48bb83a281f31664122835d087a0ba412c85e30322190407c810902161ca400f875d03be4d1221ec5990aea10f44378aa505ca0bb40c882450bc6040409793ad00f24c3c565443d94fe214c538427b814209ec22140a393ca028c4f64345868a4f4424b93ec88130d149f68599092a2ba21d1ca7302622aca1b3c035033104ce573813314fd0d162ba8b8e866b14d446e8a7d092a2eec38742b585d218ba13dc4251211086e29982b51125060e2c985308007000c545818300061f1c10d827b0ae64dec2988ad684f727e41418ad284371f1c001821b25f22b5a10dc5350f8e000c006818313f215cc0628a7703aa0cf409a83590a9615242a1937b0bde24242418777153a10c43ad832d116e078c555835b0e8e0c8c19a8251060a1f3a0c1c0030f8e09ec10d81830a6a27e41a28ad7085a2b521a2c00d14ee2b4c155c4a1177626320c1c27b000614d41ac8795213a1f040c1421b8a6a000c006827b0556168c3e389f907460d1410d84a10b6621743eb916914da157453543458b462c145838b0914aa128480984710d4a0d9c57a82a70cc20d121d1c00d15a6290c42a8a76855714d41ac85990f2a16bc84e885d03061aac3eb8b0522d229a213dc7c725f2000c56b85350f8e000c06282ab0b324be413d82810b5e1ca442f87d115aa0cd62d184bb017e024454e851d0a460b9429d8101275a2b0a155c00313f109ee56b82ab0a6a16642d7885d1f0e09ec17fc70922ee451c555802d15390aae0068a7684372d9c2ae8b6880870b4c3b740038086125424b89ff0086125c3e3800325f2280a001c21b0086125c00183351401086e0218497001a27b2021c0030086086c15582ff01420e1458e8671163a15d42d4853527da45bc42e82a7018221043528443084a20521c2c57508890bfe155821b00060bfc50942ab8436010c00680030f8e28145778af1266e19b452793ed10ba3e1c8a3903915da1c2417784bb0b1a03f41c2828e84371f1c00180430746086c00682ab0a6a15d42d988610f721f2c050914515ce2bac21e80ad081216941d9872685570e8c10d800d0d3e29fc29a82ab0b6621843dc885d1f0e15d453e8a810cda451c2d282a716ca29c43528a7507664c5c0dc42ab8a6a16cc42e88610fae3e1c15587b925b6296433686dd16ca40e4529876305de14ec78143a3801a4fb41c7c85d1f0e459a17fc2af2225086e00685750b321bb42d8885d1f0e1002021c043001a000c3e382ff25f214d45dd821a85ff14d4001800d00861664537886f1525010e29a80c500861f1c97c800d000615d42d9885b10ba21847c28f870f960e3c21f859906b20a0417f83a3087b4514050889315950e8e3948a7f228e29c425d858d245e03f483c8724871f003400193d113da21bc50042ab9f0e1f5c96d914714a1010e29285b310ba3e1c3e392f9001a000c2ba843f06b23b4c35285250aea000c00687c725f216cc42e8f87091e10fc1408729018a21843e580430a76244421e81f583ea29ca021c7c706b60cf409a85a3001a12ec2c6853b0906009433d843103c619cc10b832304be010c3c18431026a163424184bb21f60e3c1dc84650046007c1d192f70b1d010e12f858d09761f1c19e800d02160aec155801f028e052c81f8043008a163c99881cc891f031429285b310ba3e1c3e392f9001a000c2ba84ad05021ccc2478a012226281a256ca372226283a247c1350a4a16cc42e8f87001a163429d8483004a19ec21881e30ce60afa245c0a1271910fe575911315011006573911314f9086e58f911315e5))) (q (q (ReplayFast.packedGroup 6 0x2cbc1928108845b0d2c0168003054a0024939885b1f0a2ae411682e9255e4ccc54542a5805a000c1a58593001214a49398a9d10be1edc40b878e852300b456b80e3852200b400180e2853b000c00440e38306038c5b0429185220a4e0168ad6852303140168003001214a4939885d1f0e2ae456a873105fe0a4a117c2cb15a907b629a83f4837337d452f407780ee2992096c0f105ca04b20ccc24724b90606185838082670b6c152402d805a0da42ba8003026603720b4c2eb25a504ce294859702d216ba098c003009d029e0838735107500b60c085a902aa029c2d4822f03da15d4001804f0a52125c2cb85ad10ba3e1c0cc80a7080204cc05685a70aea14a424b85970b5a21843dc885d1082216c424835f0db21a943d48729005a29fc05084430372154c1d384f6805b02b42ba8529092e165c2d6885d1f0e216c40681310f0e1e0417982f50e12282c01683a28333029c0cc82858b5208be2168150833308bc06281350676029c1af8779000606640ec823d050a1b2414e90c083334be42ba865f0a52125c2cb85ad10ba3e1c4768199048e06140888ab3020e38420ccc5750cbe14a424b85970b5a21843dc885d1f0e216c4068291269e28cc33682bd12260bcc17a87810dba2d94354839f14161c2c3b18a9b152e091c176886b1d4a3a8c41983f9082610147508199199d0a468a38aa2850309641758b708437041c4f9413384360cd40994181830203143e380a7000627ec21685750b2e14a41c785ae843728e48898a4a8303060410d89f5000615d44fd8281117627ba140c5290b2e16bc42f87b70fa2216c406834113e60d544e88595141603ac384825102e60a420f6d2f9014d076e2d3855c830327d410d8341014e0ba40f6889905020604384842d0aea14a42cb85af10ba3e1c4ff8fb9140106061b187790682096409a832303b649b417492a90302215c14380711ffd0a06053821b03da0a0496e828885030d0417485750a52165c2d7885d04b24e6c4f2423585ca285a10dc21b13ea029c2ba800313f614a42cb85af10ba3e1c21682be8437000c2ba89fb0b2e14a42d7885d0fae279473889f08417159499d41ed800627ea0c1c5290e622092060c0a10ce21b740f692ef01b1029e3e380a70182000c06280091406082c05f82808183000c06280091406082c0c185750a52125c2cb85ad10be1edc3e8885d10821fe455380c115d22a0455a80a10ce216544e8844103da086c84640c186b615d429484970b2e16b442e87f915d22a04050832d0ce207bc153911d22de074c3528a950182090411a4183818a000c004833d0722060a140c5750a52165c24b85ad10ba3e1c21f422f8b52346a105c003018a0024154818283eb2ad40838280833318cc74f418382220b12053c0c504160664053831d000600242ef885b1f0a397442e87f9092e15d40c181f505fa2ac20c1c0030012177c42d8f8510ba1fe495781830b3208ba0c1c18315220bf617e9096863b000c0cc80a70012177c42d8f85026a0aa413d835d03b221b443186a50cfe3f842dc8273032a098c288868b16250aa612381848417000c00481990bbe216c42f87b7014e14a48ac870900123e1419e820b26660b4c9a8420b872209ea0ccc0030aea002429480a7033216642d7820b10b63e1472e89ff13e612541a6822f90da1a94120815303222de40a0823320d6418c4bc420b8012216c7c28e5d067a0e444f94199800600242cc85750b5e216c7c28e5d0f561ddc09a857513fe27cc24a835b069a0764117886304be03de8fd8272817b1ce427d40a7814e0d1424b8003001215d42cc85290b5e21747c385a9017a1a7c20080ad01ed04c6098855714e103de7af8f690972104420983f9080a3dd46898f471e5a18cc84c83ac817b000c0048345014e15d42cc85290b5e216c7c28e5d092e0e8c19e8390814f000c00480a70aea166429485af10b63e1472e885d1f0e4abc05e80f715620c7455940f79052076419e81350e6221b435285b905520adc64b40bd90ba3e1c42d8f8515220c7454940a78006092c00485750b3214a42d7885b1f0a397405e835d03b2029c5598111059621b454b86a5245e47ec07b867c814f07641ae824b10b63e1419e8135041621b435285b9033608345e78c85014e066205ec5750b32002429485af10ba3e1c42d8f8504f61cc49578a9311da02f414943458aea166400180090a5216bc42e8f8722ce000c004852906890dbe15a89f0868b00242ba85990b5e216c7c28e5d13e615d42cc85af10ba3e1c42d8f85057e4abc15a89ee863b44d41799096862b4a9c42d42c5956a041c3a682818e6a38ea13dce5d255e2a1211bc1070e622ad20c1d2af14dd057e29787310501038e19583530b324fa42f0836f10363e147c384f92781010e1708042800716a4001815480ef39c4594404385b62c8a001c003001a038c0218ad315ae29dc4fc8535094216cc42e87d71f0e45cc4c68a4303062b52001c00d01c6000c1ae80430b32031409a8ad314ee27e429a883509422b542d987770b26216c7c282411cae2aac176819102a60c540af8ebd00ee143c28484790bcd05e653b8333027e03ac3918be481c7038c0bc800311361a5435f824520e9038e00680c50006038c222937b008608b647e8aaa843f290c7388a9c82fb08b42d941798006226c0218ad70006) (ReplayFast.packedGroup 6 0x1edc52582e5069a1eec56542af8ef20abc21583ec885b14a4144442b826a023c16591c700110fb615792f915ce2804549808f0ef229fc21482d1065a12849f6885f0f6e1f44430883d10ba1fe41728535069a2b2c39e839f012a44821a6c07d259e18fc1f6829c85a319ec00442afa5f20b441a6842b09420abc8a3442ba30a27921a6c53506990b4697c8ae7230a2922138c4290b4e18fc2c482710dba1a943308ae10b560b44230442785962802212c23f1f7910262548408805b00b4569441985c20d4428c44059bea2afa200c4df12f10e8619590ce868312a41a0425b8b16096a17ec52505f904c609b81308007099c001415b8a76056a168c3a105a10fe62dd8e7687eb27bc2b78a3a872f29244ff8ae9093a16648b8416595962b340b28ac8871b27fc1fc8a008707393c76642fb98460bea1afc2c904e64a421aac48b26fa29da199c4c705f50be62d482f885d314a416fc3ad00110a261a28008850f0ccc98993d684f716a40aa82670152000a096d3a1025a2e1457d89d683eb3d4c71684f11e79078e1e68f3e81b7036c75e417b82f60e320afc6450e5503e6323864b004502a619c80f880e3318465d400380061f1c038838e81031de42d3848880e3032c2d4842704f60ba412c80cb01024a1419c84ed0b520fd4038840524e6104c42e913702be2932038c3f505d209641ad8589067204d491780fd03ea419c1aa80a91a5600d4339882b0cb2078c25985d30a8243741438691034a01c4379810f089e0394271427b89da04440658081250a4be420c857724e6216c7c2827b05bd020606585a9084e020414480cb09da16a43cb815103eb0ba412c8339026a48bc07e9067015234ac01a819f0ce61a440f185d321b90206144852909da04443a6835f017e10942bb808103e90d7e55880bd15d10b7e16f8ab485130a242bb92730856096419c885d05d244dc065835f017e3e1c43087cb085a100412c8577026a48bc833839706aa0254384865927b629f44f6888f070629d2215c4ed022210ac216c0cb241e0312215c57724e621747c3842b05be29ca215c98d05be2ac2144c0bf019616a42128289084f483c0a84289817e14a41a682e904b20ce407e87ff05111096276811108332acc16fc10705be38441bf8e1e8827057c575408b8d761212016c4330059000e001808a8823055c8e74401880229221a6cae7140229fc1a68a4a87eb0ce41fa4003818a0eb4001440982ae1bba202c5770af2292a200ca39131a292a1fcc577131a126c7634077a50a01da1c7ca830f8e0e3c2d4807702a24a1454983f91b0629ba1fcc5770a6a0ce497c8a950b3245dc2d78a8510ba09641748f8701fa25fa1fac2ef049a4bf21c7c0cb018a02fc907838e875b04d41a2438f952627bc548838f14dd066619d81988747175499a439f88520e0a1c7c535055505ee0bd8123023a36aa1c6ccbf19c6046465743858e6a287a18ec52706390e06254834110f90d562b6842a869b12844c09172868b471c012800f894a003c4bb43418d6e10a410782b102ae0e8492043359b06032a18ec73123c50c5601c906e861b14cc3e6430b86621dc47df42ff885216248018d63203d0bae17582fd85fa1d040bc42fd87aa0f841f18cea85e733f479a83cf19e10bae6748cfa85a701241d242c780e6043a07fc00701fd0b1633087090f190afe3d6888d0e2d0af63f88716856b22cc3cd42a9866644fa153c52f05210a9631c81c8853b14ac45f417f8696164c894817e85231cc473192ae85031b04163845b08361552132c349061a1a0418f41d7884e1a9c33281d70ca5096e8628a26845f1844243422d82e63e944098b4d07190056439914b0c0a0cfc2c2877706ba08f40ec8c23002a144416481950b7106e623285168307024443a41799e3a3d341ee8cfc826307641b085ea825b4e845c2891882133b9c6a884371dfd03de07b85ec81c704b473840cb8f8e023e06585a902aa023c2d4800304b6038c0168111018a2aac9bd82930a5249cc42f82ef0fa20b7c07e817b025d038e3e3808f018a0a04021808f018a0d0c09a839701c60ba4016813115aa2b4c9bd927310ba3e1c4c68a77048e05cc3f240e390e2010a047c7c7011e032e062842d0085023e0168003159e08bc54e4077a5f2010e0168ad70212038c0bc8077005a000c06e8529017a2d1459d835301962984021931f0e46286c047826510ce0b4c3de924b1afe2bf2021c04304ca286a05ec5290b320d5c39c80bd0a8a478a03bc18301c600b40bc807715720a04148418382f2000c06e4077830605e4071802d000602fc03b85790372299203bd273054a3f3403b418382f200b40018b510c2a299a0bcc02d000605e4567802d0a5216640c18545017a2aaa0c1d273062a2aaa0bcc10902f2060c0168ad30a5200b4116808f13f108b6016885b1f0a209c545821f848206120c1c29d02f3038c084802d03062b4c0bc8579148505e6521927310b621747c287d7104e087c54582b502f1060e0168003159d038e9bd80e2821300b456b80c503060424001802d001214a41168ab905220a048f08293820e2aaa148cdf5153908b605f822d153a2be4555422d86960e420c1c02d021215dc56a40bd9cba041c05e410985260314148822d03060a4406282a7045a00b40018109064e4eac58042a7845a00b400182a58306)) (q (ReplayFast.packedGroup 6 0xd1c06b80cb16fa01ea06bd36f06c2031c1a381d9026a085c2f6936303220a5406b80d900d6043c12f847308fe0b241918b7d0c0e31c46338c57180a0f0484440d983220d840b4823b018e061406b804f26c61a9406c80ed01de0c94170838915ae2bac7c78ae881df2b049b186a5080a2af455c934f1f6621b2076ca99154e0d4c5518aa5016a2a7206cc9f513e237d450140d7818e17b406488d8818f031c069c33b029d034635f9362818f17b4044823b03b2031c9d380cb8d12308c03d40c784764d8c2f6819103b20224483935b201e4d2c1be8175220617f40e540c583b24d5c7d740c38bfa440a05ec77b0efa008a053cb371fed026e23b850081330bac17e809902f20f64791409987ca3c6a04bc58d02b5023e6678ea301a634f2043c0d11b11020e1a385dd0b8e0812018c003006101de11f86bf16f1011e2cf85708087000c043402d80061ad2007c2d9042500363988384800703142d4815500060034021802d0136003c13d800d154e02f454b84ed005a000c0478042805b16a44668077001e09ec0068043000600b404b859915462a6441a8a710cbe02f40238a9680ef003c13d802d012e2a940068043026a0a24006804301f609ec001865b02fe003c05e87c715462a5c25093ed10b63e14041402d81ae003e007800301320034021802d0f8e026403b809700122be455987c700060264006804304f6023e35f84a908520914421833d06ba1644176819122be2de411880c70632051c77d814b028221449c2808f2381026e004802d826a1afc01640998132003e0078096813300340218135085a025c0068043026a029c04d80991561026e0068043026a0d14001800d00861f1c0538009008e2b9c04b87310006003402187c7013609ec0bf80c3091a1274564842903c2158404740c385ca000c2d9885f0f6e09041768191054a1db2053c0a7013600340218135068a000c3e3800d0086128404b80090e9a16cc42f87b70fa2218441e885b1f0a0b9439890970f7e0d343b691e50e1218e412084a51d7d029e001821f0f8d026e006804305d21f1c04b800d0086000c04d833104de198414b86610efe16640068043073e27b41c689f68137026c3e3809704f60034021813500060d140048af9140227fc4f9817f03c20b943988561014e27dc24d8d5f0539029e006804308521294047409b8f8e025c00680430006197c32d804715f2287204cc0bd0511025e3e38097001a010c09a82890006090400684ed0e9a13b455a8111020e089a04bc21f0005023e12082ed0322071c0e484171321011e1b08347026a076410b9245016608f41028609006a011c3f4835e810713b42cc80030482054c1768191038e072429480650106105c04240838482054c1768191038e3af40a09031082a072203dc1d906c2085c0b1823f03b20d8410b842503360d9c1068206805b168c93580c90059017e1728950805b21f4254859108520e2c34683b70ae20b8c26084108007000c0068a95005a2a4c007838e8007031409a80cb00060a22007c5770b3207b2001c00300f60d642bb831c800704d40658289001e017c03d80cb066a000c3e39285154a29fc0ea83590ee60034209854b255e0b9445888b5054e20fc134830d0cc20e7c565407b826a00340018aa7008600b457582cb0511017e09a800d00860a2400189f1084e003400189f11406003c02f809713d9017e2d487ab02a900b606582f9001f0034041808f005a029c573805f1492000c55188e50cbe2b6c53e800f072e059202fc5770b1210cc0068ae915220d642cc893f026a0d140018adb154649cc294833108322174430885f1102478c1378abd1f0e1f2c3e886af0d5a1cdc330833d0f0a0e7c38a805f15921eb424e807d10f6036433b8095013602640a5807b01d61ec4081812a814f023c0068ae901062a44016842906b216640538a490af2030c53e81d522e20e5c04e8287091a1cbc56440c3801a2ba418e865e814f1ddc047800d15d22a4401684290d2e0b440018a7d1546025e0ea852906b21dcc95782e5063a22c4148854b0ac500b6016808f812e1664047865f0106029c14183f514dd029e04780c2812f023c32f80cb0106003456f8a81075a12840068a4d0af205f400781ac811f032c041808f01da0e3c00684a10a5216cc43387bd04162a1c42f87b715f22a1439882e5053a025c544408f801a023c13d8aa6811f003454a80cb0106128429485b310ce1ef41058ac1094214a42d9885f0f6e1f44430883d10b6203400680a705ca2ad41a682ed011e2b32076c4a1104e22d441f8e728107020c06bc27b13e1020e00693d113fe27bc50190ef11621f5c04189f901ae27ec8c083ad13c9035e213800d27a227fc4f78a0321de22d441f88b10ff2020c4fc83590ee62394294927313ca16cc2a5848d093610a434b89f713da495c172832d03aa0c1433081eb0521030e16f80ca812f0bb4047c4a51dfd00363e38115050a00341c78003011e4be455289f1154614d425082ab0b6629c4430885f0cbe1ee43e885970d5201ec04b9245016603ac4e88a970f7609c454d40978a6a12842d9885d0fae244c2bb8a3d02ee185c8c3813f23b619a4331870b01de03b404b81e880f701ec06180d6801b0abc97c83ed001a0b2c02743ed801a013c4728529011e280457384a10b66218442f883d0fa2) (ReplayFast.packedGroup 6 0x84366836917a21234874877522b244641b187090c0a198459c8373103e20743dc87b70db21a943d187290ed604fc1278eaf05e2288c4f18453207e006499182c3259104fe340841b0a5e0372082c021151103064668105018207c4564410580062b32060cac9018229044fb82e700422a245618351020a2b2c195857b1f3e2fdc863822114ea1c243308637153504160108a89119a3dfc88c8a750cc20c9c0ea80a104320fba060c9f701822aa40108105027e14b44388b16827f0084001852d163104160608aa900062d5c4388ad281830ca41a782dd06d6206c3eb817e8043000c08a8acc8007000c01089f71f3e2b0c21480c1148200944cb82d08007000c53a40c1800600844fb83530afe16d453a4021820a2b2a001c1051596030454d80211482265c001402186a623341b480211032206c7c281de81830414565835321d6290499d881b1f0e03045648d8316222b0a082c105064e030456488cd1efe29d2082c0c115920da4082813f01b904160a988cc81fb129c0cd910103da47a2060d0e9018203f48e88a7506a635fc40c8f85119a00942cf842903c22a2494d82d081fb2b2c07e8aa9020a233207ed30d10323e141b48e5d075a0372060c0c106a602d2060c0c101fa060c52040fd95521ccc16e835313ee2b0c24c91eb1032206c40e8f8510821edc971879b0f322a242a785430d4a0a1c2218095014225e49348a7504762de40a340c1919a1614012836901fa0d840c88183148204d41a589f715860b9c1b991f91036207c06e87f90f961ee40b4818b14ea0c9c060418b8cfe09842f640c1893207bc06081d3219105a61b089f705ce0dcc40e87b71036210440c8f8506d247e406e849903220d4c0b48a9b064a062c394820b0f32153c2a186a5050e4d8c22180a114e9062e3ee88cc83070d4c0c589f681fb27dc1a988cd23d620647c2836923f203740f58a4115121aac0c187988007099c0018587068604d4012836901ba167407e853909760e1a06bc0d702221d341678e3a840337c46f987551bd9060e394818283e3477408a84a70b06168401286bb0dae407c100851283d70d4c0c5c3290276062c1b841df8566425c06e418b90361f5c520817fa4f62b0a0b5c55916a5028e1aa80a313f1059e14d8ea31d423a7c1e08aa882bf1b1413240b5959602d456141538b0a081a09fc59b04250416012832b13ee47ac40d87d70ff23e1c0828a75241a19bc520812b15120d8409f89db153504fe09a82590686490c917412b9f0e19bc994854b0ff20cac1a881d5223a0c2c04a922f153504168f5881b1f0e316456188050fae041454480d3241e21e452040d386a22a6c155845501a62902082c23b03b20d84012810507522a6a082c32b05c24ce45208135248a0d1c05980eb06460814128816681c350541d240d781ae2cfc5ad40d78e621cd45a1400f8e660d5c3b982d904a63e14406800f10221e64150815303d6074c8a440d3894e140a02fc15501a602fc138935901ae043c081827101f64a1402f80a10255017e13d832d05ae09c407d9285067e1ddc09f8135223245640bf86610cf2017c00c8e3f01c2054c3f781d5223a0c8c3fb837706f2301c6048e5081c304fc09a9285067e1ddc1ae832303be02e40558245027e446433c833f02be0c7a02fc13f22b21c2488c8661026a0cb416b825304e20cfc3bb897901d6038413b88031012202c40687fb0fa644740a9835d25f20c8c06881d30ee60d5c02f873303e220440a582a3054205ac326810503162eaa13dc13b02a109c601889fe83c709c413d81e3050633ca165c5cd0e850abe05e86d28557461454d40478b0610a402342a5854a0fa2153c61b21a90a9623180491f190a762c08d8482eb05d44618cef078233e214bce111da2046c6e342938c8a1b2a148ce311042379a144cdcf0236387a143c6610d9e1da458942859c66344408b8dec850709ec1e58d0484f709c40f183e1079233d20f1c3e507c6078a138c2f31e6a0f9c1e88f36843f1744777421d843e1e44417821c84df3b8c77b84371a9909a629f8ff684830a4c567423f9dfa353c21b8ee4844f182c2fa421f8f22087c1ec83c119e9087e67583cd1e2d084e173873104170d4c41140cb89ba21cc38c8539097616742c291410eee15c42af874701961482103c53912e107ae0a9824502b5072602180fa82f3091c120817914dd066e25385830cd6446a0bcc1790cde1dfc123824d048216040a681c90b3e27548ee84a70852009429c81eb03360fac7f641eda78e445430f419b8b3e358c0cd851283d7322c45c41c98cde1dfc34f80bb1ad61b8c0e48a1083d314bc3df41c990aa29720d6c5c91939066e2e291e900de46320bec583081905e61268241152105de6f68e3302323c22038c17700e204a40938ca082ef32d470c81251b4505d603c85c111860f341ec8f18815b02b453b866f15a9035606a8ad282cb090461140d9987631ec0948b9a805b0b9c172802d01b1058e30086070df1000e00185ce82b7000c389415380062a3a0a5c003158d04fe0018a468257000c568410f80062aba081c003154103ee00189fc81df000c57b40ed80062cc206cc0031655035e0018a7a81a7000c57140d180062b92065c46b10e9031e6818eff018b06fc764407b80f64d8c11d80d1018a0d1c069407b847617b404480c7026a)))) (q (q (q (ReplayFast.packedGroup 6 0xace23f80a481b716840a18373103a1edc3b6876f0e521c2406d87a4855b32b40f18ca685570ab4155820703fa3382156cedf19ba088477a42ab99b2051c77042a799c63b9c1038efe854b0a940b481e919dd0a9667c82071e310a8e6898f4702f23cb2137c26f1e4a0524794426f8442000c7b2413d9cee499c01b8ce6815309bc09e80a881c30fcc26b80e107790a867a78f3927be38aa14dcf67028e3d4a146c28d1e4e3d4c1038d08851b0a3479081f319dd0a3605380031a050a1e4c490ed0d210a0e0bc8ce2825f01d4097400f8e661c44198800e845b26d41164031849a00c2140ceb51d7605e466b41df84ea077c0f681ef1ecd091668181791e79077e67c8f3d1e8a17040a48f408193129c2cf8583015e45ac35f824512e21cb4064816503361bdc43e868706f6077a13dccd502f23aca0c2c18502a1026e04d861084ef344410e8cee84eb342468881eb19f1099e0f8801884cb09940f980a719a1099666980031d6105660ac861b00b219443f687f50e1a35ba10ac65100b2186c10a8882831718840c542618b3a197206bc03f074a172406b42258c4a1bec89382250e9d09766868f5703d23d0a10fc567043e3bac27a8f04843f13c410f425982824f1c34742538ce209460a981430db9093e0a189fe849715ec1d0407f877e01fa11ac3bf0729089e1df83aa80070f74001422187be000a10ec3db000508662498002842714dc001420b893e000a103c3d9000507f61eb800283e70f8c00141f18a56000a0f7c3d3000507b61e8800283d70f3c00141e9879a000a0f1c3cb0005067e1e4800282f30f1c0014173878a000a0b8c3c3000505a61e0800282930f9c001414787ca000a0a2c3e10005050e31f800281ff229461140e58b1605ca02cc059054d030e36f80c2817b02f419040db860e42e206ac60105a5004e00980fe815b050435140a787aa000a00cc0dd2282013a007c0190a8615443c2800f113d01f60ec833b06ba0c8a03ac07d0005012e05680d4806b01d407d859f0096160401a91b3014e0fcc1f885c2819b386c780811f19c101c60388178810f3a8c0438cce80eb00d402591b3014e0fcc0d0860f0c6a0ae40cf81a5019a01d407285ca80eb01d401a804b2366029c1f981a10c1e18d415c819f199e3a9408f8e0880eb033401a804b2366029c1f883f30342183c31a82b9033e069403a80db024e04a4651816901cb050c0b8839b240202ea03ac075019b00d402591b3014e0fc41f981a10c1e18d415c819f019a11f42e54075806a012c8d980a707e606843078635057201d40f18089003e403c0a4814701c901c60a2807083c701d40258089003e00d48d980a707e6068430786350572115c0f180e5828a01c40728e0083c702241cd90b683c316f404d41df8c4e075604d83bc83a70b9c11a418b80c246620bad1592232161458785b70b821ddc268853f09aa1c6432b80030abe189c311848505261a748fd90ff02e9060e25d889d0ae105fe01f810482f301c4586811b023e32920b9c719245505a64678129273d026604c84230005055e2648e0082a71244001414b897e1cec81e41458232048408e8caa827f21a400d413d887249c2096c145000504ae088817a820b416411383a481b300d47fb84470cb9035e0348465053a0ef2069c58d17fd032e00689fa81831a1c0ab80bd25f502d621081e3000502a61378d49086a352a052c41d043a000a04fc12d0005027643b8c58810313fc2a684fc80a3131c443401986ae0ad2001c0190006053a010c4af090900660a58019000629040108acb26722a6c7cc80eb00a22b348ed8095066e27dc8e6809d158629d447085470c560204341911a810323842c083390e3a0974380828d06fe308c04040518f2a00640018a4100422b2c99c8a9b23b60cdc0a58051159227dc8e6809d158629d425a824b09ba1e5c06b405180422b2c0018a410032476c04a8f9901d64ce454d89f710aa29d4177824711e1008601080bf1535008600c800314820cbc73880f10afa04f456191d1004229d200cc019153602fc565814b00a21f7c455800314822e2c33088e10a8e18ac2d087790b024be4564870f1586129c8ee840d10ca144c63786d5190d014656687df1156000c5208acb1f221c24012814b0b02006454d809f0b3a137429c84bb08c623bc4fb80a905de014454480d914ea45142b884471585027e00c8acb15361f547c2814b158a035c95781790f2d01461238173277d008604e89f6803300640a587d900422b2c0288acd0f6e21cc38481e9158900863ef88ab00063eac520401982961f64403801900420ab40a54021955216741338003148209d438485810a72137425d82a509c217342e487dd211e4de43a5401982961f7c455853923ba000c52080f113ee2b0c7d5809f1596032c09c8bd3216e2ec2001c003156e05340a5400380062b3487488cd003204141a880c105ce0dcc40d80b51596008490780d280430304565812b14e9006606080210d9a23341b485850032054c0f28349014a47447e890b9155243a42e082db027e4cf40fe89790db6288c77381090dcd054e1b4814f018200843668369049e04fe46687750032149409f87a11dba0d8c554911922b218141b48b390e6a3abc06e828105e104fe46691590e121dd41b185a106d21e8c3948b3903e5006646685a10182) (ReplayFast.packedGroup 6 0x3822013c00f00f60344178865b026a009c0ba8112804f003c066807b01a20bc4400865b068e0ec47bf821101da13b404f867f0476071c08288750c4a02843a5928d01ca41742fa919f021a4c2c13f804d010e3a8411388370fea1f147218cc71a76009c03f4105a7ea003a076c0dd02221d3410f409f801e027c05a84ab0209033600780cd0b0e03b4469400d801a086c70e41138476073a076c00f0a7e0336007807b01a20bc4400865b1efe1ddc2c38135020a03b413c82ab05be1704066824f00ea337c10e8cd881db003c08282f110020d1c313811301da0aaa082c00f068e47ec0824113801e42e426a85c1055503de2e0800e80f701ec09880f68037006c08989f8813f107c04f410fa37a08c203dc13503b20d841a3821700f64d8c42c82c882073fb400740fb801e02d424681de81a30534007c00f01f5030600b864e811f10a42d180c080bf3fd4003900a8087344c7af81e91e8d003e0ad8155049a06140aa815b25f2010c081810f02b61b3402f8155001e0342036c1d1010e023c03682032216419200fc67f0326007a089c153057103c609c8137003d03be7b68f4903d63dda076c0cb01d621341108f6681d705240018f2a819709dc68440a1802e3eea04ac2a504890186030809513fe03ec2ed89f313f61e543a680cb020e044471d4061812a27fc126879713e23eac4548375014201844f740a181f609343cb89f11f56227c7c292af0bb627ea030c0fb13f2018433a80af13d9025619b89f90cda44d44548375012a03ac05089f9066e19b489a88a70ff60aa44f68113230a27c2075c9f9066e44d444f8f8513e60d5c94e409593f20cdc89a889f1f0a03b404a89fb1cba27ca04ac6ab13f20cdc89a88a906ea19b42be813b01f622b48ec938f13de03ac04a833b179e076411e835d1ce2059410289f11f1a09f40fb40ed8d5627e419b913511520dd433680a193de018609d88ad271e03c41b7403d9c4e13cc7a540319de200c467c80750252048c07d8f411bba170426b82a51e7900c677881791e8200c46ee81191c4e019481890d7007a00fc6ab8e751e3217ec1358dad0fce20b403080fb0b823cf421b82c280c300fc78c80610b823cf40fe818880c305440e480ed014247ec07740319de205e47a0803b09d6135c87f80111e32364c85b8d5702fa033c79e8ebb0b8212e4018806082fb05f40c4cf4503863aea0bec17d01f607f458d417d9de20e4c7a082b502f3049c0908ddd281e389a089c24705de08b204dc0170bb10186257815480b73c2477381731de1012e77882831dcd01067fd8286806f111c267402d838606c4118401b8416086456940178bfa006c01680170c92026c0ad85c11e161d947b4401b805a005c32485ff0c06026c00d815b094e17f49f7864b006e091c025403782b64fbc9df8e6b0b82044c10986931e0d00b600b86490bfe056c32585c104263db200dc01b0c96005c30186010bfa17fc0168f2d1efa3a0c01b8df90fc21fac0208d9d08de0a8c0e18ed680833b5c0e181ab05463a7423680591ef500b600d80170c0618042ff864b0b9205e40208189005a05f475d82810fc2016c0d887eb206a3a3482a80611db900b60c48017003600b425385c90c9617fc300860302f2010430186011caa363c1408d7b1206079c6a341898c0205e475a404188de11b402081b11d6a335c0018ed11fe2047470840418bca3ad474682651db2186c02c8041031243b414c8da084cb1fb43f1817d9caa4ff476d41798036005c04d86030c0217fc324864b038606ac0bc8cef1e623a4c73680291bf21f843f5903521623ccc0308f1908de11b487680411e5d01862e485cd2146427c030417982b61804132815b0bfe180c300846f08da05e4015800302fa17047b5417d88de17fc0ad86030c0209c40be82d884e317046cc417d80b205f42e08e7c82fb1fb43f18df90b823db20bccc9f05a63332020c61b00b2361c6ba401b8c96192400b809b0c023b9c75781c302b6338c00182d6802f09c42fe86491ebe056c2fe860102fa167c30182711cee026c32585e905c230b46158edf02f23a8c01b81c303560b7466e8e8f20fe385c08b8dc900821f843f5801b1dfa142c165920905a2005a020cc2b185a05bc8198d4b03ca010405d932320c602e42c38ff50862456a170c2711d92070c13886010c96340c146824520fe231a16fc46b2791079e21d81e714ed0b7676f8ef3000633720bccea31dbe3ba40e18178848b0914790417982f2337216dceb51d7605c47684265856a099216ccccd1d26000c2e08e9884cb170413242d78b823c1a169cce31a2a345c6778cc300b200dc27342c3806e0e6215ac2b503da000c78c42b599f205c46774265909e21340d7c1791e8105662368f6a80c301848d6413d8a0e42f204dc1c1038a09c4300864b05863ac41328c111d7a334c60982b520fe382c08b8dc1013611ec168409b858607041388601038a192c1328ebd18223ac415a86031caa17fc7628cd320fe382c08b8dc10bd217f40d78e8909a6304c04d8d8b1d8204f40ac8ec285a311d426542cf83ce326213dc21304f63ae2161c64902b617040e0864b04263b4215accd302f23ada138c64b0c920ad413882b995a608644ff42718bfa18042468649056a05f413842b58c960ad40a9820b13f10ad6325820b01f6123430085fd02f9)) (q (ReplayFast.packedGroup 6 0x366c7b88e9b1ee637a402c81d990d200ca0eac55b012206120a9c1b5191633b46858b950c02054c1d2807f000e3fd404f8d85012211940364153972a322c0108429008e131c0a982671a0d06d60da8d12839f020c23284cc8393020c23284ce836b051c0da81cf01223fec0e48ff709ae01fc26a84c701ee378408b814702920e9c6458c6d1d2a39dc7ae82a11c0200cc3168d950fc23d6c3f586128393322c0e441cf82923da20e4c0f718da05b20dac1470c7209bc07b8f1e835301a401f80e0819f0fdc03490d71b822f0c5e08dc51b7a347472380a7086e040c6e189f9019e05346b8402f874e00bc6e08bc3178237140cf81c91b8640540b6c4c7008d00be1d381c3035206d40df8db71bbe36e46e6819f039e18846f284d5007e40c46f590ff1b5217e41368d870fda1f8c6fc816d005e079468f8113207d073e0e781e303fa37420e7cddb02d2374a0e4cdbd02d236fa0e3c2ad195106e60dc82131edd06e607b8f791e96078c7b141af83de078c65441ab9e8a051c67c41a5834a06ac67c819f1a0506ae0f981ed1e7906967a98d0903d23d020d1c3530ea5023e04784a28343020c03f806c81d7188c06040cb819603ac7b382211e4d066e15a8f27035e34220cace2102d238b20c9c163074906461a98b62831301e426d814705090616041806c81c32d04070417f9a4234940b48d2282fb01bc0ea4179a3361a8432b904682eb027c03f88ee82d743fc0894161809a06e20adc21d1e8905560b981711ecd03d60f58f2a81b7027c06080a101e9001625d8004801f036c00740e181c2003a064c0c9001d035e06b800e800b0014007415384c2003a02bc057001d0546427800e829b0784007414b82fe003a07ec0fd001d04ee0ba800e82731c6c007413782d6003a098c29d001d011e023800e8257066c007412992e2003a00ac015001d02be057800e824b171400741138c3e003a087c28b001d043626e800e81db275400740e991a6003a072cf8d001d037e439800e81b347a400740cda3ea003a059d1dd001d02ae88d800e813f167400740938a7e003a043c53d001d020e2cf800e80ff1604007407b8962003a03bc4af001d01c6253800e80db170c007404d8b7e003a01cc5bd001d00d62c3800e804f161400740218b06003a00fc00f21fe00e41fb8fec801b003c013834703b204d40c8801f12d6013497f877b0e060c8c1158229001a4714010400d801e009c0c98191003e0034026896b25fe01b47f184c1032a4a3411d867f178e01c4041803508c501c600780270322007c026896b25fe0654946905c80db003c1a381d927d6171c698935f0a3608ac1148020809b003400f802703260644026806d00e206541a383b480e3003c1a393eb0b8e130c3bd867b20f2112a036c00f0b3a3f8c845404d801e14e4006c00f003e25ac013823b032203441a38071009a103c0d281a1034600342e09108801b044406e8801001a01fc333806c809b009c00f8071032204440c980d1068e171c03b807b05e2013203dc191022206540d192f1041a131413190cb01d101de03b8195041a4bc40d28b7d02c101de26282630e0e13640744071801e25ac85a404da19601c2025c4ab001d007e01381930476064433f80d1068e076409a880105e2045400f804d0ad215ac19182290126130c025404d801e034411d8115004e06440ca81930cfe01343a68539001e009c08a819101a219fc11d8193032a013497f874d0b3a4a3403b851f20ba043203bc00f022a009c0c8874d0b3a0344178867f0b0e146c2e183fd013d013600782f1100201dc0888fe30b3a024428e807b009a0ff4468407b806a0fdc85681d0809b0ecc0264077801e161c09a804b0b3a1484291853d010a0094060857103a210a469b82690555007e08a8027032203441788801032a064c1a381d906220c6c15d80770fd2238c00f4077801e08ec1a393eb0b8e098c3a587dd0095013604280c10555012e02680dc804f003c025807b01a20bc403b8113002e021c01380ab07f6027c20381110b3a12ec28e906d08c502ae007807b01a20bc403b80870b0e027c2e1859d0221012e03d80d105e201dc40080870096338c78381f31dfd012e00780d100ee021c03d880105e202ac11d81c7026a027c0888e7b0b3a036402540ab80f6021c03b80d105e2234204fd2a50e9204a4a02409791e6025c9638cbe812f049408f8daa810f003c2e0807700f603441a381d9047620041788097248a021c00782f10a7a04aa04bc00f0a7e003c03d80d105e2200411d8077068e07642c38135012e02cc90e80250b6e114422482a6812f0764043c301054d01de00780870a7e08ec33f8087004e01ec068834721fe0214818823300d201dc922809705e2003c2e0924502ee00c40f187ae80ef01ec06884d710020bc403b86c70182016a04bc1bd01864bc2043c02700f619fc043809f257e019406f80970109027e043867f09760c3a043c00f03b208ec33f8587026a021c1fe810f062e027c17b8232813f003c2cf85870cfe0ff40ec810f062e238c09a847f08ea052c2b8408780f603440ec823b013e0bc4043409f86ca4d02043c0d100f601fe40080ec804f009c03d807f0122021c0558065010a1d7c00740918a72003a043c07f001e02449fa407f801e03441788801068e0ec406e823b009b1d347568111046e) (ReplayFast.packedGroup 6 0x5247108e33006e025a02ec4f509de38c202ac0eb0249013e07b802d09ae06ac3e4803f035601e40278e2d1bc60464063404f82d6006a016c059002703dc0aa40098012013c05f8012803b00744bc400b80ee0e9c02a808d0016002406e804f13f61a641268c2f067e03cc0a5925d022205fc10c824080170e9c0528083011a015403b807f00ca19847c0807d038a06c400b86450dbe0a4c24284bd00c643fc01690d709d6002c2748d7700ba1bec10b871d0d420b348fd880103ee13d4083823f0345022e6179159069640fc0694065811a01540328699014a01dc04581c30c8a1bd435986bb0eae053c01682c100c1022e03b83a700b101960688065245e0294046805500ee01f40e281bd038605cc37a81d30d7e4adc160407d874e029403e406581a2015403f83a7014a023403b90d700c640f4242808b0d6e019486e90cb09d1019606890cb074e01dc86b806500ce40fc12480d10df2071444282cd1002059a052c3a700aa023480a8077007e43fc04583a5059606e427a860b010a0194033903d00fe20e409484d700fe01dc37c81bf049a0a3c16688011c3d023602a83a700ee020c83b806321fe00fc1024055874e01dc052808d0042020c43e842920ee1b7c22f80550681023604683a700ee0252046c0a501aa0e9c03b808d04861b940e08485115e05ea057c0dd01be013a046c0a50c024f0c03b9361014a18049e1900b00160e9c03b8ff7011a1b7c2428d7701aa4b22046c08d041227b2052c3a700ee02d405284c709aa01fc05780b103ce078c0f48b91008e020c2b8842f1fee072c0e880770dee058c0c985d70d7e001c27282b71a5102c605783a700ee02d405284d7035e131c0588cfd18d631a40238ff7022e07440e581df075e064a058c1ef00ee340a057c077015e078405780771eb102be1d38077016a090c05284d5044e131c0f381e303d22e440238ff7015e07340e38123033a1d6468740af874e01dc05a80a509ae06bc26a822703c607a40f3824d01ba131c5c880471fee330401987e10fd6069c66590a3052a041c08881de8133062c851408d80860fe40f482cf1ca902260ec90a280fb01dc02c406b8c0e12da02ac135002a053a022c213025d005604480d100d602ec9ad9381016e421c97680af0676005402288451062358403e85b900aa20a48c9808d0c0a02643068b9d17d2045c100409982ca08c2046c16506ba3324157405580d6034497680bb047a015203ec0c3056501ae068806b00fa0234031831520ca1b1c058408d80fa11fc035845901a2029431186df018208cc1238223260d01f60358459085200840688083024a472c064816500fa0c5404680990bfa0dec70080e7026d0266010806b08b2049406880830852472c064816500fa0c5404681fb0132039c1c580d104b24b2c5ce40e781da05f2046c1ad0c4e1ddc06f8157013101f61ae806f03f207fc7f780b080d703440958153008a01f4832806b00c6039c04681530166135c5cd8be7022e2f4a073c247031d02360a98083008e0114068808d026d01f60b28c8504e601f4073804681630d7419d80b1204e1a0c9af82728467020c02a8021027210a420583ff24823e0424085fd01f21b7c3118c230ef640ac05e857101be0e74382869b00fa195202ac0d101764d6c97680af18460054422882900aa3584118ccc900f9060603f8467226500b612681c503024adc1ae86bf005902be06880bb015e4bb201ec03d1e8108b605080eb247108ae31380c0843f078c7b341818626060207ac0f51e8105d6048817482e70824754817283472cec5a48a6103462d1a0adc209043d055607a8f4102b63c6207ac15501e908a612486f6843308646ae422784ba089c0f781e31a01089e67b81471e7508960418380843f0e0c4f640f581ea3c9a10bcfd70d760892108cf4b1ec607a468c41e783ce07a40a38c5c83cf2e4c0f18b88827f2e5c5bb8b7b16ea298c5cc813f0065077e0ef81e6841b33bc0a38f2a839f10a4041822f0249007e0349115003e036202cc1cf00b1081686b8102840738b40fe8e3283ef385c70a81691c25079e0f38cb683bf077c71281471c4506560ca8e26824702d426b812283ab07540fb8c730006312a0fbc1490442311a0eacb91171a08745c14123824606ba0e3c1d5038e3ba40a38eec838f07bc0f48ef48247071c4928117024607a470a41e7997a078c65c41c7835e07544928119197a078c65b41af838e06bc6ed81e91bbd06be0e381af028e37620e7c1cf02d207f47a240599e4201647ac41e5858e044412f913c811b131c03f857113ba02320efc1e903de38a20d5c1e50356077c0f48d1083cb3d6479e81e183de340a0efc1e30355075666e8cdb03c633820e7cf211e32078c7954173815229da02cc1731e79010e02c81b500850146022900b00a2430a030ca03140201844f241b580b2344c07b8f4703da3da201bc03701a901666898059036a000c07b8f68836b344c02c82071ebd054e01080710819016664581b502a6016405981c980e205b42514059836a01640a9cc7f189e18041bd4059836a054c79681d51916073c7fb846f08da3fec02f81c900b1075664584650261054e796808302a606d464581d50262322c02f807f1eaa15c40f984c71ec907567fb8153036a11dc23a81d51ff6017c7aa81f31eca135426b80599cfe))) (q (q (ReplayFast.packedGroup 6 0xbb40184039849a007600e814e806f01c417f403380960772017c1db029d008e03f8482800b0244002401d806600bc09a80770046022c00e813b04b604b2011c02f0122002c0118037000e1f2467c4037806600bc048803727be001a01bc03700ee1724322862d077608a40bc86ee806f01dc037861108fe0ef437786f70492466a019c083005e02440118035026a01dc60f80331ff610a41078341039e102437b84870c620eec12188af20ca4adc917845d09ae0e8c09f8512806704d4112402f810600d403b806c8047008c03b810c8047020c01a807700da009403c813500ee008c017800120fe020c289812c805f01e40118077005e0004096807302820382017d07f000d008e09a822500460504003402380f201dc04a900b0355000e001803d09e201747b740178222005a00cc111000d005e0498000802704444fd821b0005004603f899e801312ec04880750426050c0ba80db1a09001e0768001802200240008007002e06fc00980f7052d004e01d83fd0025005e00880090002001c001801700760ff402d812101ee03d200bc009000603dc14881210511004600480f7000e071400882130521004600381c3007600241fe8009000203dc16d40098002001c00481c3002213ac0348ec91d6a05a475d4011800e00240e28001000600443d78291002e006408c8ddd02d2375a00ccef102d23b9a00bc1c5038618e401280691c8e435c6118103029a0b0406789f902320422004c0070002016403484eb001203143d740098002000c003805900d213ac0048119002e07f477381bf1d69005e000800700b201a42758177037e3b52004c0091bad004608d8dd7014e378a004c1fd1bd90006008800707ee00040df81c51d763b540f18ec8800300440868009000e00fc042806721fe0fdc00c80110006000400b84d5015e1ebc08380231bba078c017402382323bc478780891d21005e003803f21fe0fdc00880568013001c01f808507ee004400b81752016135c018800903e2087c0fa4017802e001a00cc0071fee005e01f83f702d5004607b8007089a00fc00183f7010a0044033804d00e205d48058ff7074a00640f881070c163da47a08e991cfa428c07787ed0fc605bc0198d65216e379a003c02301ee008c01280170c7206ac021813d006e340c5cd81fd19de014401c810d098e0ef42b8800708ea4164377801a80a3340c0fe8cef173618e402881aa806f18e401b4051804a04f42894043802e18e40118043006f08840a380371e41010e31c81ab0c62340c68c81fd19de13543aa8d16802f000c0288d11002e18a43138625199a33e410884f5053e026200bc05117363444011802501821b3402f8cf9027a04343088ffb193e333400b84751a2a085402186e919ad005e00b807f045e01942b8405f821a002a028c02300a23d6402f84d709b5017e001811d054e070476440518046000c02f8051012a189c09e822b040e31540128117023a375c15381bb007239b40be82d1090e3cbc03180430da221fc6a940638dd23ad2028c1e90046009400184d70c02018c0288c65024a011c0758065897a0ac2028c1e909ae018c08b813d0456008426b802517a6019403e86e900a1019609e822b00421b7c028c0512201018e8058007021a045c7fa8ddc80bf081c011820d006f135c0c4402380460694146803700be018c7ac81f31a21018e0a481451a05017e0d2828d006e0a6c6844037821a02cc02f40238046032c0128003012e137c024803703e2047c05782751736027c0b0908a806f032c03b8d091ece07bc03a8f4113fe46ec0da86cf02b1008e03b8023074e066c04b84df020a02bc0f8805d01423dba011c003006e008c08f8cf8804700dc011800700064004232811f004a2e6c09840379e8201dc115402380ee008c115819a804701c48054003804638b403880231c5a012c0118e2d00c6000c71980231c5a2f9c5f4821d03d605247108e2701ae32fa001c0231c5a000c20a90151c42020c0328e3102e200dc7134065804603dc7164003804638b407b80231c5a012c65f8be717d238c400181ed1c42389c02f807f0be5008e05280231c422f9c5f4802b00ca389c0cf816d1c610196032802b004638845f38be90c4e472465f81f31c62219404686df039102360328627004638840158be917ce472465f81f31c6204f4432848d1c6e01f437481b70086014470186d11a4d01f619986f480cb00ac0118e211c66051c0f18cbf225a389a015c0930165008e0118065004202d41c9848d17ce081c0ca8cbf0c4e007c04780c0804701940108433016a0e4c2468be717d201f465f802b01620ffc713808d1c6e188c04184a30852011c2fe8f81004602f437e8e3b1c7218742fb8df7213208d2046c065086602d430c8df7106638447e781b71bf6380a03ec065016a105c0594065816a1234046807d082e100c05b806501d22b4c0139299086a030c71a40b7816a193403ec08d014e01f471840b5891a03b410140b19c6203b4053408d811a32fc103807f01d10296046848d0341023624680ed011a32fc0a3820703d238cc7108e27021a017a046c0ed00fb123403e81a91c42080c0e18e1080fb1234713819503c6405471940658d9a03b400d406381ee38c201bce31006e0ff41fb803b1c4236ac10e8e33038a049c70f403797ce2fa47188cbf0006) (ReplayFast.packedGroup 5 0x27fc076822d0286091c611800f0122004a007c08301da01fc809806d03020072001c00313e9003608080008007020c005800d003e27fc00180930122050c4fd802f001e009c51b8a1d06c6026c01140278016000c04989ff003e27e43368c591f120942011c00b003603dc7ac400f8016000c04889fb13fe024c0a18525003e0b9c4fc8373001e207c40e80310f721edc4f682510ede0d2416240038016003417389ff004627ec2978003004e3c1c7b381bf028618ec68481a703663a6473e8053031a00a43e1403185ce0c9c5a78a02804f008c4fd852f1da1000e0018026805f0b9c0c84027801603b40604003804627ec29785d50b92174c01386270342000c01781c501f207040dd827b112a056a017c52f05ce3c1a001c02313f614bc1738f070016007c4cc8831004e18a431186270c4a008c4fd852f06d202fc91c8f6f00060bc40e093630e6222bc2f28a14804f002c01189fb0a5e27fc0d0804b02863d9a011c0ed001612ec4ff8143042600e2006c3690062037401e8023052a0b9c874800b02be12ec04889ff032e0bc4006803b12c23e4c01940238016020c1b4803101ba12ec01e8027003e008c0178b030471008e00589ed13fe007c4fc834f05ce47cc40f87b904a60da401880dd007a0a54874819705e2020c0058777004e12ec09a85710696007c4fc804b004610c4181896111f641f434e80b90f1a1004054403d8016007c4ff89f9013a2802018c03d00160d3c4ff803f00861cd400f810705aa14bc17389f9141604cc17a815d04aa061c12b8819103a075c3db859500621db2021c00b003e0b9c4ff824b13f100fe005801f020e1cd41a782e713fe27e416a824b0016041c39a852f069e0b9c4ff803f06da206440e880d10921edc5058133010216543b682551c8618f415e403f869e0bd4505803d901e20747c140318c7a0afa00fc0b30126020c0188369004a01c4048803d003e46c4289401f801608ac048801f025900f60058055009d00c601889f5001600f481189fb0a5e0d6c4ff82ed0086024c00589ff13f614bc021839d0e5200fa021c083001604e40a1809b1ecd00f60598093140600f44fd873106b60bb401fc00b01ee00040f287c903560284108403d8166021c01280f70002042c286850501fe011a01dc00b0286084c06d8f008073036c7b34031803201c4086401d93f6044410d81f11c5d002e041810f00ee043400e800b007200c41c882ed06b6308c184803b227a089201dc01d0062002c01c8c2305da1ac47fd82248063020c00580170199002e03b801d021a00e40058ffb00320bb41ad81e50d61002e03b810d0032007403b810d0016)) (q (ReplayFast.packedGroup 4 0x2600580ed0006002426b800d00661ed400c400d800600b40208016801703b40488009806e084c6848007804a012c01280930341000e0068013134628fc0058ab9003a03b4003803700061f240048d0280170034009802b006e000c01d80010f92002c681400d85ce0dcc40e87d101da003401f401f804203f4038811301b244549e380690206007c011806a804b05d43e48000801f00ac03880b3021a003a008c03700fe024401484bb007a11941dc8011184603c40ea8b8d06fe01245b98b7e801f040c00784d501bd003e0558103098e003c0178031024a455406c400f848e23ac021400b80f6003a004c0f7026a00d4012800f08d603ec01980388007000c00580088087020c17d403f808a000a01ec00b01b5006e005801a8077082c00140398106060a01bc075000500ce00580a08063002c0d6402f801600da014c08311dd009e9b080028047020c107401f96de000a00ec4990005004e0058abc801f000c03a800101ba1f240f881508007000c00f80d1001e1e54030801f13f227942be80ed0002084c08080e3017e27c2007ca030006003c0cc800b003e000c06881db12561a7c05d80a31ad5003e005800301a2076c00f89f913fe003c4f68115002627a45858a128027002c00f89f913fe444c45387b901da094a007c00b0006) (q (ReplayFast.packedGroup 2 0x62004c007021a0062003c0070332000a003c07f00060344004837f001606140868093000e003c00a801e800f00dc00180d1000e02ec00d80a31935002e000800701ee2342004c00305da000c00080d1000e002404880f7004e09640bd40098002001c2e5400181da0024006800b015a0002006c0d10005) (ReplayFast.packedGroup 1 0x2002c00280e50c16002407b8003000e02cc0258011074a41f4082400b800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28868 : (runProg 6 (evenMask 217) (s28868,get4 s28868 0) p28868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h60 h64 h72 h76 h79 h80 h84 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28868 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1139,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1139,Z1139⟩,⟨Z1853,Z6444,Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z7318,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3823,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1347,(R (R Z5221 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u103 Z2024 103),Z6660,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2769,Z7555,Z2769,Z2769⟩⟩,⟨⟨Z512,Z4176,Z512,Z512⟩,⟨(R u29 Z1477 29),Z5475,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2217,Z6860,Z2217,Z2217⟩,⟨(R u113 Z2933 113),Z7712,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z927,Z4448,Z927,Z927⟩,⟨(R Z1654 u128 128),Z5988,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7088,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1183,(R Z4854 u72 72),Z1183,Z1183⟩,⟨Z1869,(R (R (R Z6489 u24 24) u64 64) u128 128),Z1869,Z1869⟩,⟨(R u49 Z2591 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z263,Z3874,Z263,Z263⟩,⟨Z1382,(R (R Z5242 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2050,Z6748,Z2050,Z2050⟩,⟨Z2785,(R Z7634 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4210 u15 15) u79 79),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1498 93),Z5587,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2238,Z6922,Z2238,Z2238⟩,⟨Z2990,(R (R Z7747 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1017 84),Z4518,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u106 Z1755 106),Z6060,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u109 Z2411 109),(R (R Z7172 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1232 84),(R (R Z5063 u15 15) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1947,Z6536,Z1947,Z1947⟩,⟨(R Z2651 u20 20),Z7492,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z300,(R (R (R Z3983 u15 15) u72 72) u79 79),Z300,Z300⟩,⟨Z1404,(R (R Z5267 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u109 Z2121 109),Z6800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2827 103),(R Z7662 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4238 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z5670,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6975 u24 24),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3042,(R (R Z7781 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1033 84),Z4604,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1819,(R Z6186 u24 24),Z1819,Z1819⟩,⟨(R u80 Z2479 80),(R Z7230 u24 24),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),Z5129,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z6592,Z1975,Z1975⟩,⟨Z2734,Z7519,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),(R Z4036 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1425 12),(R (R Z5303 u15 15) u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u106 Z2183 106),Z6833,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2870,Z7691,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5805,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2318 109),Z7017,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3066 60),(R (R Z7816 u64 64) u128 128),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u93 Z1083 93),Z4720,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,Z6272,Z1835,Z1835⟩,⟨(R u113 Z2518 113),Z7267,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1144,(R Z4804 u72 72),Z1144,Z1144⟩,⟨Z1857,(R Z6451 u24 24),Z1857,Z1857⟩,⟨(R u113 Z2555 113),(R Z7332 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R (R Z5225 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u103 Z2028 103),(R (R Z6672 u64 64) u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2773,(R Z7570 u24 24),Z2773,Z2773⟩⟩,⟨⟨Z554,(R (R Z4194 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1485 93),Z5480,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2222,(R (R Z6868 u64 64) u128 128),Z2222,Z2222⟩,⟨Z2946,(R (R Z7722 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z958 u20 20),Z4468,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5996,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7107 u24 24),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,(R Z4864 u72 72),Z1191,Z1191⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6500,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2605 113),Z7371,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨Z1388,(R (R Z5248 u15 15) u79 79),Z1388,Z1388⟩,⟨(R u103 Z2059 103),Z6756,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2794,(R Z7638 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4215 u15 15) u79 79),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1503 29),Z5599,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u12 Z2249 12),Z6946,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2999,Z7754,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1021 84),Z4546,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1786 u39 39),Z6072,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2435,Z7182,Z2435,Z2435⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1240 84),(R (R Z5069 u15 15) u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1956,Z6544,Z1956,Z1956⟩,⟨(R u84 Z2667 84),(R Z7501 u24 24),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u103 Z345 103),(R Z3998 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1408,(R (R Z5273 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u106 Z2165 106),Z6809,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2833 103),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4247 u15 15) u79 79),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1535 93),Z5679,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2300 45),Z6982,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3046 u124 124),(R (R Z7795 u64 64) u128 128),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u84 Z1037 84),Z4614,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1823,Z6200,Z1823,Z1823⟩,⟨(R u113 Z2506 113),Z7240,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,Z5161,Z1316,Z1316⟩,⟨(R u103 Z2007 103),Z6606,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2745,Z7524,Z2745,Z2745⟩⟩,⟨⟨Z455,(R (R Z4123 u15 15) u79 79),Z455,Z455⟩,⟨Z1440,(R (R Z5309 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u106 Z2187 106),Z6841,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2879,Z7697,Z2879,Z2879⟩⟩,⟨⟨Z900,Z4362,Z900,Z900⟩,⟨Z1606,Z5813,Z1606,Z1606⟩,⟨(R u109 Z2322 109),Z7028,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7826 u64 64) u128 128),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4766 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1840,(R (R Z6292 u64 64) u128 128),Z1840,Z1840⟩,⟨Z2522,Z7278,Z2522,Z2522⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,(R Z4817 u72 72),Z1148,Z1148⟩,⟨Z1861,(R Z6462 u24 24),Z1861,Z1861⟩,⟨Z2575,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,(R (R Z5231 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2042,Z6704,Z2042,Z2042⟩,⟨Z2777,(R (R Z7587 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4200 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1489 93),Z5527,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2229,(R (R Z6873 u64 64) u128 128),Z2229,Z2229⟩,⟨(R u60 Z2959 60),(R (R Z7732 u64 64) u128 128),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u84 Z967 84),Z4492,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6006,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2364 109),(R (R Z7127 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1196,(R Z4875 u72 72),Z1196,Z1196⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6512,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2615 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z1392,(R (R Z5254 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2067,Z6766,Z2067,Z2067⟩,⟨(R Z2810 u39 39),(R Z7644 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4220 u15 15) u79 79),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5620,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2259 60),Z6950,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3005 60),(R (R Z7767 u64 64) u128 128),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u84 Z1025 84),Z4556,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1791 u39 39),(R (R Z6098 u64 64) u128 128),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7205,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z5089,Z1254,Z1254⟩,⟨Z1964,Z6560,Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R Z7506 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,(R Z4007 u72 72),Z360,Z360⟩,⟨Z1412,(R (R Z5280 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u106 Z2174 106),(R Z6819 u24 24),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2843,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4252 u15 15) u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1555 29),Z5719,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2305 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3050 u124 124),Z7800,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u84 Z1041 84),Z4680,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1827,Z6228,Z1827,Z1827⟩,⟨(R u113 Z2510 113),Z7248,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R (R Z5209 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u103 Z2011 103),(R (R Z6628 u64 64) u128 128),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2750,Z7533,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z471 12),Z4134,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5429,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2198,Z6848,Z2198,Z2198⟩,⟨(R Z2888 u128 128),(R (R Z7704 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4380,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5958,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2328 109),(R Z7041 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7833,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1120,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1120,Z1120⟩,⟨Z1845,(R (R Z6400 u64 64) u128 128),Z1845,Z1845⟩,⟨(R u49 Z2526 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1171 u24 24),(R Z4839 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1865,(R Z6476 u24 24),Z1865,Z1865⟩,⟨(R u49 Z2587 49),Z7346,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z250,Z3864,Z250,Z250⟩,⟨Z1369,(R (R Z5236 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2046,(R Z6719 u24 24),Z2046,Z2046⟩,⟨Z2781,(R (R Z7617 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4204 u15 15) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),Z5550,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2234,(R (R Z6883 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u106 Z2978 106),(R (R Z7740 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z979,Z4512,Z979,Z979⟩,⟨(R Z1737 u42 42),Z6024,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u45 Z2385 45),(R (R Z7157 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R (R Z5058 u15 15) u79 79),Z1200,Z1200⟩,⟨Z1940,Z6528,Z1940,Z1940⟩,⟨Z2628,(R (R Z7396 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),(R Z3978 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1396,(R (R Z5259 u15 15) u79 79),Z1396,Z1396⟩,⟨(R Z2082 u72 72),Z6771,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2820,(R Z7653 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4234 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5653,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u106 Z2269 106),(R (R Z6958 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3018,Z7771,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1029 84),Z4576,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z1809 103),(R (R Z6168 u64 64) u128 128),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u80 Z2470 80),Z7221,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),Z5098,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z6576,Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z7513,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4028 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u60 Z1417 60),(R (R Z5298 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2178 106),Z6829,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7684 u24 24) u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4326,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5775,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2314 109),Z7010,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3056 60),(R (R Z7807 u64 64) u128 128),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u93 Z1070 93),Z4696,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R Z6248 u24 24),Z1831,Z1831⟩,⟨(R u113 Z2514 113),Z7257,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3454⟩⟩,⟨⟨⟨Z141,Z3801,Z141,Z141⟩,⟨Z1335,(R (R Z5216 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u103 Z2019 103),Z6648,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2762,Z7546,Z2762,Z2762⟩⟩,⟨⟨Z502,Z4151,Z502,Z502⟩,⟨(R u29 Z1471 29),Z5439,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2211,(R (R Z6855 u64 64) u128 128),Z2211,Z2211⟩,⟨(R Z2892 u128 128),Z7708,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u84 Z923 84),Z4430,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u80 Z1640 80),Z5976,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2333 45),(R Z7083 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7842 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1131,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1131,Z1131⟩,⟨Z1849,Z6416,Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z7309,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1140,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1140,Z1140⟩,⟨Z1854,(R (R Z6446 u64 64) u128 128),Z1854,Z1854⟩,⟨(R u113 Z2552 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3825,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1348,(R (R Z5222 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u103 Z2025 103),Z6664,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2770,(R (R Z7560 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z516 12),Z4182,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1478 29),Z5476,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2218,(R (R Z6862 u64 64) u128 128),Z2218,Z2218⟩,⟨(R u113 Z2934 113),Z7713,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z934,Z4452,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5990,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),Z7089,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1184,(R Z4859 u72 72),Z1184,Z1184⟩,⟨Z1870,(R (R (R Z6490 u24 24) u64 64) u128 128),Z1870,Z1870⟩,⟨(R u113 Z2602 113),Z7362,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z1383,(R (R Z5243 u15 15) u79 79),Z1383,Z1383⟩,⟨(R Z2052 u39 39),(R Z6752 u24 24),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2786,(R Z7635 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4211 u15 15) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1499 93),Z5589,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2241,Z6923,Z2241,Z2241⟩,⟨(R u106 Z2991 106),Z7748,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u84 Z1018 84),Z4520,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u106 Z1758 106),Z6062,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7177,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1234 84),(R (R Z5064 u15 15) u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1948,Z6538,Z1948,Z1948⟩,⟨Z2660,Z7494,Z2660,Z2660⟩⟩,⟨⟨Z306,(R (R (R Z3984 u15 15) u72 72) u79 79),Z306,Z306⟩,⟨Z1405,(R (R Z5268 u15 15) u79 79),Z1405,Z1405⟩,⟨(R u109 Z2122 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2829 103),(R Z7663 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4239 u15 15) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),Z5671,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2297 45),(R Z6979 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,Z7784,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1034 84),Z4606,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1820,(R Z6188 u24 24),Z1820,Z1820⟩,⟨(R Z2482 u128 128),(R Z7231 u24 24),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),Z5132,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,Z6596,Z1976,Z1976⟩,⟨Z2736,Z7520,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z446 65),(R Z4044 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),(R (R Z5305 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2184 106),(R (R Z6838 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2872,Z7692,Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4352,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z5807,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2319 109),Z7019,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3067 60),(R (R Z7817 u64 64) u128 128),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z1091,Z4732,Z1091,Z1091⟩,⟨Z1836,Z6284,Z1836,Z1836⟩,⟨(R u113 Z2519 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1145,(R Z4809 u72 72),Z1145,Z1145⟩,⟨Z1858,(R Z6452 u24 24),Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R Z7335 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R (R Z5226 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u103 Z2029 103),(R (R Z6686 u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2774,(R Z7576 u24 24),Z2774,Z2774⟩⟩,⟨⟨Z558,(R (R Z4195 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 Z1486 93),Z5499,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,Z6869,Z2223,Z2223⟩,⟨(R u60 Z2947 60),(R (R Z7726 u64 64) u128 128),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z959 u20 20),Z4470,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5998,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7110 u24 24),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1192,(R Z4867 u72 72),Z1192,Z1192⟩,⟨(R u109 Z1905 109),Z6502,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z7372,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨Z1389,(R (R Z5249 u15 15) u79 79),Z1389,Z1389⟩,⟨(R u103 Z2061 103),Z6757,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2796,(R Z7640 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4216 u15 15) u79 79),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5603,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2250 60),(R Z6947 u24 24),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3000 60),(R (R Z7758 u64 64) u128 128),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u84 Z1022 84),Z4548,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1787 u39 39),Z6077,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2456 u64 64),(R (R Z7187 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1242,(R (R Z5071 u15 15) u79 79),Z1242,Z1242⟩,⟨Z1957,Z6546,Z1957,Z1957⟩,⟨(R u84 Z2670 84),(R Z7502 u24 24),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4000 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1409,(R (R Z5275 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u106 Z2166 106),Z6812,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2835,(R Z7667 u24 24),Z2835,Z2835⟩⟩,⟨⟨Z722,(R (R Z4248 u15 15) u79 79),Z722,Z722⟩,⟨(R u93 Z1536 93),Z5694,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2301 45),Z6984,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3047 u124 124),(R (R Z7796 u64 64) u128 128),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u84 Z1038 84),Z4616,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1824,Z6208,Z1824,Z1824⟩,⟨(R u113 Z2507 113),Z7241,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,Z5163,Z1321,Z1321⟩,⟨(R u103 Z2008 103),Z6608,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2746,Z7525,Z2746,Z2746⟩⟩,⟨⟨Z459,(R (R Z4124 u15 15) u79 79),Z459,Z459⟩,⟨(R u84 Z1441 84),(R (R Z5312 u15 15) u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u106 Z2188 106),Z6842,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2882,Z7698,Z2882,Z2882⟩⟩,⟨⟨Z901,Z4364,Z901,Z901⟩,⟨(R (R Z1627 u16 16) u24 24),Z5853,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2323 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7829 u64 64) u128 128),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4767 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1841,(R Z6356 u24 24),Z1841,Z1841⟩,⟨(R u49 Z2523 49),Z7280,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1161,(R Z4824 u72 72),Z1161,Z1161⟩,⟨Z1862,(R Z6464 u24 24),Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z7343,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1359,(R (R Z5233 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2043,(R (R Z6706 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2778,(R (R Z7596 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4201 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z5531,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2230,(R (R Z6877 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u60 Z2961 60),Z7733,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u84 Z968 84),Z4498,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1712,Z6008,Z1712,Z1712⟩,⟨(R u109 Z2365 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1197,(R Z4899 u72 72),Z1197,Z1197⟩,⟨Z1924,Z6516,Z1924,Z1924⟩,⟨(R u113 Z2616 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,⟨Z1393,(R (R Z5256 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2068,(R Z6767 u24 24),Z2068,Z2068⟩,⟨(R u103 Z2816 103),(R Z7645 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4230 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5621,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u12 Z2260 12),Z6952,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3006 60),(R (R Z7768 u64 64) u128 128),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u84 Z1026 84),Z4566,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z1796 103),(R (R Z6100 u64 64) u128 128),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7206,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z5092,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,Z6564,Z1966,Z1966⟩,⟨Z2705,(R Z7509 u24 24),Z2705,Z2705⟩⟩,⟨⟨Z366,(R Z4012 u72 72),Z366,Z366⟩,⟨Z1413,(R (R Z5281 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u106 Z2175 106),(R Z6821 u24 24),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2846,(R Z7676 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4314,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1557 29),Z5757,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2306 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,(R (R Z7802 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z1042,Z4686,Z1042,Z1042⟩,⟨Z1828,(R (R Z6230 u64 64) u128 128),Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z7251,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,(R (R Z5210 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u103 Z2013 103),Z6630,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2752,Z7536,Z2752,Z2752⟩⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,⟨(R u29 Z1468 29),Z5430,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2199,Z6849,Z2199,Z2199⟩,⟨Z2889,Z7705,Z2889,Z2889⟩⟩,⟨⟨(R u84 Z920 84),Z4406,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5962,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2329,Z7054,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7834,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z4772 u15 15) u72 72) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1846,(R Z6404 u24 24),Z1846,Z1846⟩,⟨(R u49 Z2528 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1172 u24 24),(R Z4840 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1866,(R Z6480 u24 24),Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z7347,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z259,Z3866,Z259,Z259⟩,⟨Z1370,(R (R Z5237 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2047,Z6723,Z2047,Z2047⟩,⟨Z2782,Z7618,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4206 u15 15) u79 79),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1495 93),Z5580,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2235,(R Z6889 u24 24),Z2235,Z2235⟩,⟨Z2979,Z7741,Z2979,Z2979⟩⟩,⟨⟨Z980,Z4514,Z980,Z980⟩,⟨(R u106 Z1749 106),(R (R Z6026 u64 64) u128 128),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u45 Z2394 45),Z7158,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1228 84),(R (R Z5059 u15 15) u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1943,(R (R Z6530 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u60 Z2633 60),(R (R Z7397 u64 64) u128 128),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z297 u72 72),(R Z3979 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1400,(R (R Z5262 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6772,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2821 103),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z671,(R (R Z4235 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1528 93),Z5654,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u106 Z2270 106),Z6960,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3037,Z7773,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1030 84),Z4584,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z1810 103),Z6172,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2472,(R Z7227 u24 24),Z2472,Z2472⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),Z5101,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z6578,Z1971,Z1971⟩,⟨(R u113 Z2719 113),Z7515,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,(R Z4030 u72 72),Z406,Z406⟩,⟨(R u12 Z1419 12),(R (R Z5299 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u106 Z2179 106),Z6830,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7686 u24 24) u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4332,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5778,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z7011,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3060 60),Z7808,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u93 Z1076 93),Z4704,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z6252,Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z7259,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3810,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1337,(R (R Z5217 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u103 Z2020 103),(R (R Z6650 u64 64) u128 128),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2763,Z7547,Z2763,Z2763⟩⟩,⟨⟨(R u106 Z503 106),Z4152,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1473 29),Z5441,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2212,Z6856,Z2212,Z2212⟩,⟨(R u113 Z2921 113),Z7709,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4432,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1644 80),Z5980,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2337 45),Z7084,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7845 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1133,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1133,Z1133⟩,⟨Z1850,Z6424,Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z7311,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1142,(R Z4799 u72 72),Z1142,Z1142⟩,⟨Z1855,(R (R Z6448 u64 64) u128 128),Z1855,Z1855⟩,⟨(R u113 Z2553 113),(R Z7320 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3826,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1349,(R (R Z5223 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u103 Z2026 103),Z6668,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2771,(R (R Z7565 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z520 12),Z4184,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1483 29),Z5477,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2219,Z6863,Z2219,Z2219⟩,⟨(R u113 Z2939 113),Z7716,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z936,Z4454,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5992,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2358 109),Z7092,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1186,(R Z4862 u72 72),Z1186,Z1186⟩,⟨Z1871,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z7364,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z269,Z3876,Z269,Z269⟩,⟨Z1384,(R (R Z5245 u15 15) u79 79),Z1384,Z1384⟩,⟨(R u103 Z2057 103),Z6753,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2787,(R Z7636 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4212 u15 15) u79 79),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1501 29),Z5592,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2242,Z6924,Z2242,Z2242⟩,⟨(R u106 Z2992 106),Z7749,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u84 Z1019 84),Z4538,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1761,Z6064,Z1761,Z1761⟩,⟨(R u109 Z2420 109),Z7180,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,(R (R Z5067 u15 15) u79 79),Z1236,Z1236⟩,⟨Z1950,Z6540,Z1950,Z1950⟩,⟨(R u84 Z2661 84),Z7495,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z3990 u72 72),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1406,(R (R Z5271 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u109 Z2128 109),(R Z6806 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2830 103),(R Z7664 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4240 u15 15) u79 79),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1533 93),Z5676,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2298 45),(R Z6980 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,(R (R Z7786 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1035 84),Z4607,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1821,Z6192,Z1821,Z1821⟩,⟨(R u49 Z2491 49),(R Z7232 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,Z5139,Z1304,Z1304⟩,⟨(R u103 Z2004 103),(R (R Z6598 u64 64) u128 128),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2737,(R (R Z7521 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z447 65),(R Z4048 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5306 u15 15) u79 79),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u106 Z2185 106),Z6839,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2873,Z7695,Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4354,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z5809,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2320 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3068 60),Z7818,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z1095,(R (R (R Z4751 u15 15) u72 72) u79 79),Z1095,Z1095⟩,⟨Z1837,Z6288,Z1837,Z1837⟩,⟨(R u113 Z2520 113),Z7272,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,(R Z4811 u72 72),Z1146,Z1146⟩,⟨Z1859,(R Z6456 u24 24),Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R Z7336 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R (R Z5229 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2030,(R (R Z6688 u64 64) u128 128),Z2030,Z2030⟩,⟨Z2775,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4196 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1487 93),Z5501,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2224,Z6871,Z2224,Z2224⟩,⟨(R u60 Z2950 60),(R (R Z7729 u64 64) u128 128),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z960 u20 20),Z4476,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6002,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7111 u24 24),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,(R Z4872 u72 72),Z1193,Z1193⟩,⟨(R u109 Z1906 109),Z6504,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z1390,(R (R Z5252 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u103 Z2062 103),Z6758,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2802,(R Z7641 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4218 u15 15) u79 79),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5612,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2251 12),Z6948,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3002 60),(R (R Z7762 u64 64) u128 128),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u84 Z1023 84),Z4550,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1788 u39 39),Z6080,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2457 u16 16),Z7202,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨(R u84 Z1245 84),(R (R Z5072 u15 15) u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1962,Z6548,Z1962,Z1962⟩,⟨(R u84 Z2673 84),(R Z7503 u24 24),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z354,(R Z4003 u72 72),Z354,Z354⟩,⟨Z1410,(R (R Z5276 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u106 Z2170 106),(R (R Z6817 u64 64) u128 128),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2840,(R Z7668 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4250 u15 15) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1553,Z5697,Z1553,Z1553⟩,⟨(R u45 Z2302 45),Z6987,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3048 u124 124),Z7797,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u84 Z1039 84),Z4620,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1825,Z6212,Z1825,Z1825⟩,⟨(R u113 Z2508 113),Z7242,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,Z5164,Z1322,Z1322⟩,⟨(R u103 Z2009 103),Z6612,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2748,(R (R Z7530 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z460 12),Z4130,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u84 Z1444 84),Z5418,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2189,Z6843,Z2189,Z2189⟩,⟨Z2885,Z7699,Z2885,Z2885⟩⟩,⟨⟨(R Z905 u20 20),Z4372,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5864,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2325 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7831 u64 64) u128 128),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z4769 u15 15) u72 72) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1843,Z6360,Z1843,Z1843⟩,⟨(R u49 Z2524 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R Z4825 u72 72),Z1167,Z1167⟩,⟨Z1863,(R Z6468 u24 24),Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z7344,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1360,(R (R Z5234 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2044,(R (R Z6708 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2779,Z7607,Z2779,Z2779⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4202 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1491 93),Z5542,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2231,(R (R Z6880 u64 64) u128 128),Z2231,Z2231⟩,⟨Z2964,Z7734,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z969 84),Z4499,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1735,Z6012,Z1735,Z1735⟩,⟨Z2382,Z7147,Z2382,Z2382⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1198,(R Z4900 u72 72),Z1198,Z1198⟩,⟨Z1936,Z6520,Z1936,Z1936⟩,⟨(R u113 Z2617 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3885,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1394,(R (R Z5257 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2070,Z6768,Z2070,Z2070⟩,⟨Z2817,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4231 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z5623,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6953,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3009 60),Z7769,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u84 Z1027 84),Z4568,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1797 103),Z6138,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7208,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1267 29),Z5093,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1967,(R (R Z6566 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4015 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1414,(R (R Z5283 u15 15) u79 79),Z1414,Z1414⟩,⟨(R u106 Z2176 106),(R Z6822 u24 24),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2852,(R (R (R Z7677 u24 24) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4318,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1564 29),Z5759,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2312 45),Z7001,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3054 60),Z7803,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,(R (R Z6232 u64 64) u128 128),Z1829,Z1829⟩,⟨(R u113 Z2512 113),Z7254,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,(R (R Z5212 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u103 Z2015 103),Z6632,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2754,(R (R Z7538 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u106 Z492 106),Z4146,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1469 29),Z5434,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2209,Z6850,Z2209,Z2209⟩,⟨(R Z2890 u128 128),Z7706,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u84 Z921 84),Z4414,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5964,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R (R Z7067 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7836 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1127,(R (R (R Z4773 u15 15) u72 72) u79 79),Z1127,Z1127⟩,⟨Z1847,Z6408,Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z7307,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,(R Z4847 u72 72),Z1181,Z1181⟩,⟨Z1867,(R Z6484 u24 24),Z1867,Z1867⟩,⟨(R u49 Z2589 49),Z7351,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1375,(R (R Z5238 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2048,(R Z6736 u24 24),Z2048,Z2048⟩,⟨Z2783,(R (R Z7626 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4207 u15 15) u79 79),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),Z5582,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2236,(R Z6905 u24 24),Z2236,Z2236⟩,⟨(R u106 Z2982 106),Z7742,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z988,Z4515,Z988,Z988⟩,⟨Z1750,(R (R Z6028 u64 64) u128 128),Z1750,Z1750⟩,⟨(R u109 Z2409 109),(R (R Z7166 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1229,(R (R Z5060 u15 15) u79 79),Z1229,Z1229⟩,⟨Z1945,(R (R Z6532 u64 64) u128 128),Z1945,Z1945⟩,⟨(R u60 Z2639 60),Z7490,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z298,(R Z3980 u72 72),Z298,Z298⟩,⟨Z1401,(R (R Z5264 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6773,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2822,(R Z7660 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4236 u15 15) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1529 93),Z5663,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2273,(R Z6971 u24 24),Z2273,Z2273⟩,⟨Z3038,(R (R Z7775 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1031 84),Z4588,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1815,Z6180,Z1815,Z1815⟩,⟨(R u80 Z2474 80),(R Z7228 u24 24),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),Z5106,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z6580,Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z7516,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4032 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1420 60),(R (R Z5301 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2180 106),Z6831,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7687 u24 24) u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4334,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5788,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2316 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3061 60),Z7809,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u93 Z1077 93),Z4714,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z6256,Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3813,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1342,(R (R Z5218 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u103 Z2021 103),(R (R Z6652 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2764,(R (R Z7551 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u106 Z504 106),Z4154,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1474 29),Z5445,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2213,Z6857,Z2213,Z2213⟩,⟨(R u113 Z2927 113),Z7710,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z925 84),Z4434,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1646 80),(R Z5984 u24 24),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2338 45),Z7085,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7847 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1134,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1134,Z1134⟩,⟨Z1851,Z6428,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z7314,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1143,(R Z4801 u72 72),Z1143,Z1143⟩,⟨Z1856,(R Z6449 u24 24),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z7323,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R (R Z5224 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u103 Z2027 103),(R (R Z6670 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2772,(R Z7567 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z522 12),Z4188,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1484 93),Z5479,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2220,Z6864,Z2220,Z2220⟩,⟨Z2942,(R (R Z7717 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z954,Z4466,Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5994,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2359 109),Z7093,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1190,(R Z4863 u72 72),Z1190,Z1190⟩,⟨(R u45 Z1879 45),Z6496,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2604 113),(R (R Z7369 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨Z1385,(R (R Z5246 u15 15) u79 79),Z1385,Z1385⟩,⟨(R u103 Z2058 103),Z6755,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2791,(R Z7637 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4214 u15 15) u79 79),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1502 29),Z5597,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2248 60),(R (R Z6931 u64 64) u128 128),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2994 u124 124),(R (R Z7753 u64 64) u128 128),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u84 Z1020 84),Z4540,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7181,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1238 84),(R (R Z5068 u15 15) u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1951,Z6542,Z1951,Z1951⟩,⟨(R u84 Z2664 84),(R (R Z7500 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u103 Z342 103),(R Z3992 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1407,(R (R Z5272 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u106 Z2164 106),Z6807,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2832 103),(R Z7665 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4246 u15 15) u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1534 93),Z5678,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3045,(R (R Z7790 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1036 84),Z4608,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1822,Z6196,Z1822,Z1822⟩,⟨(R u49 Z2505 49),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨(R u103 Z2006 103),(R (R Z6600 u64 64) u128 128),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2743,Z7522,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4122 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5308 u15 15) u79 79),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u106 Z2186 106),Z6840,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2878,(R (R Z7696 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z883,Z4356,Z883,Z883⟩,⟨(R Z1604 u79 79),Z5812,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2321 109),Z7024,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3072 60),(R (R Z7822 u64 64) u128 128),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z1114,(R Z4754 u72 72),Z1114,Z1114⟩,⟨Z1838,(R (R Z6290 u64 64) u128 128),Z1838,Z1838⟩,⟨(R u113 Z2521 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1147,(R Z4812 u72 72),Z1147,Z1147⟩,⟨Z1860,(R Z6460 u24 24),Z1860,Z1860⟩,⟨(R u113 Z2558 113),(R Z7341 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,(R (R Z5230 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2041,(R (R Z6700 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2776,Z7580,Z2776,Z2776⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4198 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1488 93),Z5526,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2225,Z6872,Z2225,Z2225⟩,⟨Z2953,(R (R Z7731 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z962,Z4478,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6004,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2363 109),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1195,(R Z4874 u72 72),Z1195,Z1195⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6508,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2614 113),Z7377,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z1391,(R (R Z5253 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u103 Z2064 103),(R (R Z6763 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2805,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4219 u15 15) u79 79),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1506 29),Z5619,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6949,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3003 60),(R (R Z7765 u64 64) u128 128),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u84 Z1024 84),Z4555,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1789,Z6084,Z1789,Z1789⟩,⟨(R (R Z2458 u16 16) u64 64),Z7204,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1251 u72 72),Z5088,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1963,Z6552,Z1963,Z1963⟩,⟨(R Z2675 u124 124),(R Z7505 u24 24),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z357,(R Z4006 u72 72),Z357,Z357⟩,⟨Z1411,(R (R Z5279 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u106 Z2171 106),(R Z6818 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2841,(R Z7671 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4251 u15 15) u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1554 29),Z5701,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2303 45),Z6990,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),Z7798,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z1040 84),Z4678,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1826,Z6224,Z1826,Z1826⟩,⟨(R u113 Z2509 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R (R Z5208 u15 15) u79 79),Z1323,Z1323⟩,⟨(R u103 Z2010 103),(R (R Z6626 u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2749,Z7532,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z470 12),Z4132,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u84 Z1450 84),Z5427,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2197,(R (R Z6847 u64 64) u128 128),Z2197,Z2197⟩,⟨(R Z2887 u128 128),Z7703,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4378,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5954,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),Z7039,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7832 u64 64) u128 128),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z4770 u15 15) u72 72) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1844,Z6392,Z1844,Z1844⟩,⟨(R u49 Z2525 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),(R Z4827 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1864,(R Z6472 u24 24),Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z7345,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z249,Z3863,Z249,Z249⟩,⟨Z1368,(R (R Z5235 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2045,(R (R Z6712 u64 64) u128 128),Z2045,Z2045⟩,⟨Z2780,(R (R Z7611 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4203 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z5547,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2232,(R (R Z6882 u64 64) u128 128),Z2232,Z2232⟩,⟨(R Z2971 u42 42),Z7735,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u84 Z970 84),Z4506,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1736 u42 42),Z6020,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u45 Z2383 45),(R (R Z7151 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1199,(R Z4903 u72 72),Z1199,Z1199⟩,⟨Z1937,Z6524,Z1937,Z1937⟩,⟨Z2626,(R (R Z7394 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u72 72),Z3886,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1395,(R (R Z5258 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2073,Z6770,Z2073,Z2073⟩,⟨(R u103 Z2819 103),(R Z7652 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4232 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z5648,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6957,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3011,Z7770,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z1028 84),Z4574,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1808 103),Z6148,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u80 Z2468 80),Z7209,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1278,Z5096,Z1278,Z1278⟩,⟨Z1968,(R (R Z6568 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z7512,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4016 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u12 Z1416 12),(R (R Z5284 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u106 Z2177 106),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7681 u24 24) u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4322,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5760,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2313 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3055 60),Z7805,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u29 Z1057 29),Z4694,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,Z6244,Z1830,Z1830⟩,⟨(R u113 Z2513 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨Z1330,(R (R Z5213 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u103 Z2016 103),Z6644,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2757,(R (R Z7545 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u106 Z495 106),Z4150,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1470 29),Z5438,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2210,Z6853,Z2210,Z2210⟩,⟨(R Z2891 u128 128),Z7707,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4426,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1638 80),Z5968,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2332 45),Z7082,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7841 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1128,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1128,Z1128⟩,⟨Z1848,Z6412,Z1848,Z1848⟩,⟨(R u49 Z2530 49),(R Z7308 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z4848 u72 72),Z1182,Z1182⟩,⟨Z1868,(R Z6488 u24 24),Z1868,Z1868⟩,⟨(R u49 Z2590 49),(R (R Z7352 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z262,Z3873,Z262,Z262⟩,⟨Z1380,(R (R Z5241 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2049,(R (R Z6747 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2784,(R Z7633 u24 24),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4208 u15 15) u79 79),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),Z5586,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2237,Z6911,Z2237,Z2237⟩,⟨(R u106 Z2989 106),Z7743,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u84 Z1016 84),Z4516,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7169 u64 64) u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1231,(R (R Z5062 u15 15) u79 79),Z1231,Z1231⟩,⟨Z1946,Z6534,Z1946,Z1946⟩,⟨(R u60 Z2645 60),Z7491,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z3982 u15 15) u72 72) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1402,(R (R Z5266 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6778 u64 64) u128 128),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2823 103),(R Z7661 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4237 u15 15) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),Z5666,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u106 Z2279 106),(R Z6974 u24 24),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3041,Z7776,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1032 84),Z4600,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1818,Z6184,Z1818,Z1818⟩,⟨(R u80 Z2476 80),(R Z7229 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z5118,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,Z6584,Z1974,Z1974⟩,⟨Z2731,Z7517,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),(R Z4034 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5302 u15 15) u79 79),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u106 Z2182 106),Z6832,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2867,Z7689,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4336,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z5803,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2317 109),Z7016,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3062 60),(R (R Z7811 u64 64) u128 128),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u93 Z1082 93),Z4716,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6260,Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z7266,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1343,(R (R Z5220 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u103 Z2022 103),Z6656,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2768,Z7552,Z2768,Z2768⟩⟩,⟨⟨(R Z506 u76 76),Z4156,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1475 29),Z5467,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2214,Z6858,Z2214,Z2214⟩,⟨(R u113 Z2928 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z926,Z4436,Z926,Z926⟩,⟨(R u80 Z1649 80),Z5986,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2339 45),Z7086,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,(R (R Z7851 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1137,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1137,Z1137⟩,⟨Z1852,Z6436,Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z7316,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28868 ok28868)
