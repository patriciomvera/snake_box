import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32208 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 878307490923020316) (lf 548869) (lf 548869)) (node (lf 7046750217) (lf 7895918118056491204636) (lf 7046750217) (lf 7046750217)) (node (lf 59928551661581) (lf 8855401031261475225664) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 8707836089169320017990) (lf 1957999) (lf 1957999))) (node (node (lf 909820592747806859) (lf 918841538044854318) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1482931) (lf 7527046288075924013086) (lf 1482931) (lf 1482931)) (node (lf 9003002018649834291348) (lf 130851011411976) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577880279)) (node (node (lf 46732801187861) (lf 963882483530252364) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 7379508371979579588652) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 118757188632596) (lf 1728715) (lf 1728715)) (lf 3440925)) (node (node (lf 119307280507017) (lf 6641602569237720039448) (lf 119307280507017) (lf 119307280507017)) (node (lf 112713432342661) (lf 9371864819434403758126) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 134155988795496) (lf 16443580645) (lf 16443580645)) (lf 3285391))) (node (node (node (lf 1335435) (lf 774708756708950046) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 7379481341585722294300) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 8265105225299742343240) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 8781713147352444665944) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758472325) (lf 963869282075574307) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593222676) (lf 9371729702649489375262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 7674728314962298044424) (lf 135804116066455) (lf 135804116066455)) (lf 16577667257)) (node (node (lf 117110136348821) (lf 16107462768) (lf 117110136348821) (lf 117110136348821)) (node (lf 499741) (lf 109962706092076) (lf 499741) (lf 499741)) (node (lf 15101321431) (lf 101166076067876) (lf 15101321431) (lf 15101321431)) (lf 3391803)) (node (node (lf 120958896808084) (lf 8855220865286147522584) (lf 120958896808084) (lf 120958896808084)) (node (lf 8486466154191170060422) (lf 7896071253637961613364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 8560172045895129923620) (lf 16577847527) (lf 16577847527)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 963859941058854942) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 7822284264148849655836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1080987069898653896) (lf 8855446073854818779212) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507124990184)) (node (node (lf 11745222791) (lf 12886237248) (lf 11745222791) (lf 11745222791)) (node (lf 12416508055) (lf 9371810767442782191646) (lf 12416508055) (lf 12416508055)) (node (lf 48933972287513) (lf 127552476479496) (lf 48933972287513) (lf 48933972287513)) (lf 1720444884563640414)) (node (node (lf 10268893331) (lf 1080981571400237142) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 7896161321232462676012) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 107764488110136) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178833)) (node (node (lf 1351843) (lf 9371810764144247308312) (lf 1351843) (lf 1351843)) (node (lf 57730333745221) (lf 117659824472116) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 118758396592166) (lf 7449976939) (lf 7449976939)) (lf 774702703288090648))) (node (node (node (lf 1122313) (lf 918828887084392492) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 117658213859356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544182333624451366932) (lf 9371954913417183887446) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 7852433461)) (node (node (lf 3422724115) (lf 954873085252239432) (lf 3422724115) (lf 3422724115)) (node (lf 3825639449) (lf 139648580960286) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 129751768203276) (lf 14564368585) (lf 14564368585)) (lf 3449251)) (node (node (lf 1253401) (lf 8264843990133075312664) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 9371756733043346669614) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 127556637229126) (lf 1876131) (lf 1876131)) (lf 3375457)) (node (node (lf 1026919682161262724) (lf 139648178307096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262142083443769540) (lf 112163071557696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693613) (lf 7969930296323065118788) (lf 7315693613) (lf 7315693613)) (lf 963859940656201752)))) (node (node (node (node (lf 548883) (lf 918841536836894748) (lf 548883) (lf 548883)) (node (lf 3825508361) (lf 6420241642551826022428) (lf 3825508361) (lf 3825508361)) (node (lf 114912724082829) (lf 9372026958916594040896) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995246) (lf 127556637229126) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 24740957888517) (lf 864790095440904244) (lf 24740957888517) (lf 24740957888517)) (node (lf 1990835) (lf 8264916051025648255006) (lf 1990835) (lf 1990835)) (node (lf 65426915254295) (lf 6789140484234552836104) (lf 65426915254295) (lf 65426915254295)) (lf 2089207)) (node (node (lf 117108257235091) (lf 1080976073842098252) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466539) (lf 7896017206044386557996) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 134150351650836) (lf 15101304989) (lf 15101304989)) (lf 3408159)) (node (node (lf 972861642219094152) (lf 94568200896536) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289221) (lf 131953073193006) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 1949806) (lf 15906676933) (lf 15906676933)) (lf 3178869))) (node (node (node (lf 7158066364012550996100) (lf 878300893987373086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 7895990175650529263644) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 116561923440716) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211053) (lf 129757942218856) (lf 7584211053) (lf 7584211053))) (node (node (lf 95118293049477) (lf 1008905283517022260) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 98966650126366) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 107761266884616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 15638143161)) (node (node (lf 7822230220957885309074) (lf 17046683715) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058221) (lf 9371846803936382615596) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 127554355527716) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 1288081172555022350) (lf 98966247473176) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 48933166964805) (lf 7527172400960118521908) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 8707836070477622345764) (lf 16577781927) (lf 16577781927)) (lf 3506557))) (node (node (node (lf 4764852231) (lf 1080953531370700830) (lf 4764852231) (lf 4764852231)) (node (lf 7449468971) (lf 9371810766343270563868) (lf 7449468971) (lf 7449468971)) (node (lf 16309199059) (lf 123159530176596) (lf 16309199059) (lf 16309199059)) (lf 132506990739664)) (node (node (lf 783713206178758790) (lf 954868679756505152) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16577355927) (lf 7896107270340352737310) (lf 16577355927) (lf 16577355927)) (node (lf 119311441764553) (lf 90169349013516) (lf 119311441764553) (lf 119311441764553)) (lf 140204243271870)) (node (node (lf 118208171548823) (lf 1080987068958376032) (lf 118208171548823) (lf 118208171548823)) (node (lf 2089151) (lf 8265105209906579554348) (lf 2089151) (lf 2089151)) (node (lf 123709958062288) (lf 134152767569976) (lf 123709958062288) (lf 123709958062288)) (lf 3375445)) (node (node (lf 1351717) (lf 7896107267041817853976) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 7896161325630509187124) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 108863999754296) (lf 15906726059) (lf 15906726059)) (lf 900809545872900120))) (node (node (node (lf 110511187370119) (lf 954857684640038947) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362461229) (lf 7896161312436369653788) (lf 4362461229) (lf 4362461229)) (node (lf 119311307530389) (lf 81372987424776) (lf 119311307530389) (lf 119311307530389)) (lf 134706483601589)) (node (node (lf 14161207443) (lf 1080973869248479299) (lf 14161207443) (lf 14161207443)) (node (lf 1515701) (lf 8855401012569777553438) (lf 1515701) (lf 1515701)) (node (lf 123709622395033) (lf 130851414065166) (lf 123709622395033) (lf 123709622395033)) (lf 3244301)) (node (node (lf 31337759301641) (lf 6420178589958019465240) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 7822284274044454305838) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1622086) (lf 1892515) (lf 1892515)) (lf 3514795)) (node (node (lf 15503581351) (lf 9371900836136794882072) (lf 15503581351) (lf 15503581351)) (node (lf 8560262142083443769480) (lf 8855355995265201438784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873069) (lf 8707836088069808390212) (lf 132507057873069) (lf 132507057873069)) (lf 1080953530968047640)))) (node (node (node (node (lf 1204357) (lf 954852741669879836) (lf 1204357) (lf 1204357)) (node (lf 860217) (lf 7527046286976412385308) (lf 860217) (lf 860217)) (node (lf 130306960629957) (lf 116561655005256) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 134153707094086) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537246859) (lf 900818886352986164) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864371) (lf 7084333437505344225310) (lf 64325255864371) (lf 64325255864371)) (node (lf 103366625961301253300994070) (lf 6789149491433807593480) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140204310421719)) (node (node (lf 86321931657349) (lf 14227767331) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575917) (lf 7379562415175108132908) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 7969930269934786052116) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195173)) (node (node (lf 972878684850651272) (lf 8855211858086892765208) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412670170696942895236) (lf 9371900848231422787630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 7969741127546529169444) (lf 15369543845) (lf 15369543845)) (lf 3211639))) (node (node (node (lf 9463472261) (lf 918821190502998046) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 98966515908636) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432137) (lf 139651667968076) (lf 14027432137) (lf 14027432137)) (lf 62129722695761)) (node (node (lf 1171471) (lf 1080971125033140276) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 9371756724247253647390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 108860778528776) (lf 53332287348821) (lf 53332287348821)) (lf 1108019664322756792)) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 8265060173910305767468) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018385) (lf 101166210285606) (lf 53332690018385) (lf 53332690018385)) (lf 3227973)) (node (node (lf 122056462221454) (lf 9371756720948718764056) (lf 122056462221454) (lf 122056462221454)) (node (lf 57729796874311) (lf 9371846808334429126708) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145191) (lf 7231952430489609371686) (lf 16175145191) (lf 16175145191)) (lf 3408255))) (node (node (node (lf 13355786375) (lf 783720904101576748) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810447) (lf 8855337961075482624028) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309182611) (lf 131955757547606) (lf 16309182611) (lf 16309182611)) (lf 16443662547)) (node (node (lf 14026907785) (lf 1080969474624847936) (lf 14026907785) (lf 14026907785)) (node (lf 1107989974287270054) (lf 7822338308443889827870) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101272279) (lf 118756651761676) (lf 15101272279) (lf 15101272279)) (lf 3162371)) (node (node (lf 10671546515) (lf 6346382606463792283672) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 9371954890327439704108) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 118760409858116) (lf 876611) (lf 876611)) (lf 3424599)) (node (node (lf 88255274414894044026257412) (lf 7822338305145354944536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 9371909858729212428340) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 8781713129760258621496) (lf 1941613) (lf 1941613)) (lf 918817891968114712))) (node (node (node (lf 13490135177) (lf 1008900885470511148) (lf 13490135177) (lf 13490135177)) (node (lf 7583834159) (lf 8265105201110486532124) (lf 7583834159) (lf 7583834159)) (node (lf 119311307415701) (lf 90169080578056) (lf 119311307415701) (lf 119311307415701)) (lf 134705544077493)) (node (node (lf 29139004465171) (lf 13690830883) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288703129) (lf 7527055302971760164908) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 82473304375316) (lf 778323) (lf 778323)) (lf 3326223)) (node (node (lf 48929945329673) (lf 7526983234382605828120) (lf 48929945329673) (lf 48929945329673)) (node (lf 1728707) (lf 9371810776238875213870) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1704016) (lf 1990851) (lf 1990851)) (lf 3228003)) (node (node (lf 3825524773) (lf 9372026936926361485336) (lf 3825524773) (lf 3825524773)) (node (lf 13758980235) (lf 123158187999296) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 127556503011396) (lf 132507057627309) (lf 132507057627309)) (lf 1144003925751349272)))) (node (node (node (node (lf 1204359) (lf 1080971123422527516) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 8264916049926136627228) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 139651399532616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144046262788374758) (lf 129756331606096) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112710479093899) (lf 918841538447507508) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 7822203200455068467230) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881991) (lf 7231952413996934955016) (lf 122610110881991) (lf 122610110881991)) (lf 17114783959)) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094074909) (lf 7896071249239915102252) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1228822) (lf 6510338079) (lf 6510338079)) (lf 3424565)) (node (node (lf 156134677913612) (lf 7527055291976643887128) (lf 156134677913612) (lf 156134677913612)) (node (lf 127008023044231) (lf 9371954891426951331886) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 91270471270436) (lf 16040927463) (lf 16040927463)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 13087522846) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 9371756723147742019612) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 132506252353737) (lf 9371900864724097204300) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107217)) (node (node (lf 1215997189164187654) (lf 900827140743299136) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 7822284265248361283614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 8560262102494514708488) (lf 53332287348761) (lf 53332287348761)) (lf 25502318652)) (node (node (lf 47830836371475) (lf 1144030866671910996) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341871) (lf 117659287601196) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818512) (lf 129753513033766) (lf 193520556818512) (lf 193520556818512)) (lf 3293515)) (node (node (lf 1335331) (lf 7822284261949826400280) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 8265060178308352278580) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 8560172046994641551398) (lf 132506789388489) (lf 132506789388489)) (lf 98966985793588))) (node (node (node (lf 11208417415) (lf 864785690750451747) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 8265060165114212745244) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 139654083887216) (lf 48933972254741) (lf 48933972254741)) (lf 7852679253)) (node (node (lf 13959807116) (lf 918844280247222339) (lf 13959807116) (lf 13959807116)) (node (lf 1107989973884518550) (lf 116558836432926) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564384921) (lf 7969741114352389636108) (lf 14564384921) (lf 14564384921)) (lf 3227907)) (node (node (lf 118208171532423) (lf 7526974227183351070744) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115624304824) (lf 98967723868206) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 134153572876356) (lf 1892581) (lf 1892581)) (lf 3473755)) (node (node (lf 125906229436549) (lf 116558433779736) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194661) (lf 7969885260326791331908) (lf 7584194661) (lf 7584194661)) (lf 13087473688))) (node (node (node (lf 9597722763) (lf 1144008874291871788) (lf 9597722763) (lf 9597722763)) (node (lf 925761) (lf 9372026939125384740892) (lf 925761) (lf 925761)) (node (lf 8117540287063797563540) (lf 108860778528776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 69826975162455)) (node (node (lf 46731190542357) (lf 954875276826345539) (lf 46731190542357) (lf 46731190542357)) (node (lf 516157) (lf 8264925065921484406828) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 101165002326036) (lf 1810643) (lf 1810643)) (lf 3424537)) (node (node (lf 10330573028832560988168) (lf 8264852997332330070040) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681115941660810297348) (lf 9371846805035894243374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 134154915053656) (lf 7852630117) (lf 7852630117)) (lf 3211625)) (node (node (lf 319497) (lf 7084261378811794538524) (lf 319497) (lf 319497)) (node (lf 59928551710733) (lf 8265096213702441074752) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855504637150434525356) (lf 7969930297422576746566) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 774708756574732316))))) (node (node (node (node (node (lf 548871) (lf 900827138327379996) (lf 548871) (lf 548871)) (node (lf 466981) (lf 8264852999531353325596) (lf 466981) (lf 466981)) (node (lf 12249124497688531386436) (lf 9371909865326282195008) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826572574767) (lf 118760544075846) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 134149546344456) (lf 1761367) (lf 1761367)) (lf 2023667)) (node (node (lf 83418980840614172431630340) (lf 1008918477656555596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548459) (lf 7527082324569524437036) (lf 1548459) (lf 1548459)) (node (lf 122060556353738) (lf 127553281785876) (lf 122060556353738) (lf 122060556353738)) (lf 3490077)) (node (node (lf 101715094446217) (lf 7084324427007554584600) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377215173) (lf 116559910174766) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1900648) (lf 15638241477) (lf 15638241477)) (lf 3309935))) (node (node (node (lf 1597579) (lf 774706001822973982) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 7527055294175667142684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 8855401035659521736776) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 129756868477016) (lf 1974385) (lf 1974385))) (node (node (lf 11611119757) (lf 963869287243235380) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740197) (lf 7084360459103108497438) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 7969876220142187741192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443580633)) (node (node (lf 117110136283269) (lf 16107044931) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559221) (lf 7822320301741961707564) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 107763145932836) (lf 17114603743) (lf 17114603743)) (lf 3522875)) (node (node (lf 120958896808076) (lf 9371729699350954491928) (lf 120958896808076) (lf 120958896808076)) (node (lf 1035945575395639430) (lf 8265006135112823734324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 107763145932836) (lf 16040911047) (lf 16040911047)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 963857187447791646) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 9371954907919625748556) (lf 5839167571) (lf 5839167571)) (lf 1085498367919587536)) (node (node (lf 11745353871) (lf 12885450816) (lf 11745353871) (lf 11745353871)) (node (lf 16577405095) (lf 7527172388865490616350) (lf 16577405095) (lf 16577405095)) (node (lf 53332287234073) (lf 129751499767816) (lf 53332287234073) (lf 53332287234073)) (lf 1720444884563509310)) (node (node (lf 118207768879251) (lf 1144031964036055126) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114341567) (lf 8265096202707324796972) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 108863999754296) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211601)) (node (node (lf 1368227) (lf 7527172385566955733016) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 123157382692916) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960523) (lf 7969876246530466807864) (lf 7449960523) (lf 7449960523)) (lf 810737553325326360))) (node (node (node (lf 4899151881) (lf 918841537910636588) (lf 4899151881) (lf 4899151881)) (node (lf 1071961176664227982) (lf 123155772080156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308436063486623764) (lf 9372026971011221946454) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 13724904574675183108148)) (node (node (lf 10134659219) (lf 963880277192015939) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 7896161313535881281566) (lf 4362543129) (lf 4362543129)) (node (lf 119311307448473) (lf 107761669537806) (lf 119311307448473) (lf 119311307448473)) (lf 3514795)) (node (node (lf 13745439023113) (lf 8855139800492854706200) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 7379562416274619760686) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 129755660517446) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 8412526040113556504708) (lf 7896161310237346398232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7969930299079227113608) (lf 7822338327135587500096) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315497005) (lf 8560226106682844512324) (lf 7315497005) (lf 7315497005)) (lf 963853888912908312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10940022812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 6641602571436743295004) (lf 7046897701) (lf 7046897701)) (node (lf 130305886871749) (lf 112163608428616) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 8781713137456840015942) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42333143932933) (lf 864790088998453300) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308920467) (lf 8855211861385427648542) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003847) (lf 8560027915313891016712) (lf 65426781003847) (lf 65426781003847)) (lf 16577781975)) (node (node (lf 99516339626131) (lf 1144026466477916236) (lf 99516339626131) (lf 99516339626131)) (node (lf 104466222563498) (lf 8264952087519248678956) (lf 104466222563498) (lf 104466222563498)) (node (lf 14832804045) (lf 1212436) (lf 14832804045) (lf 14832804045)) (lf 3440927)) (node (node (lf 972878684850667668) (lf 7822194189957278826520) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8412670172896167502018) (lf 139649654702126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1998964) (lf 15906676901) (lf 15906676901)) (lf 3228021))) (node (node (node (lf 872488965) (lf 864777994370547742) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 8855220867485170778140) (lf 3020201997) (lf 3020201997)) (node (lf 1513271052884082760) (lf 117661435084876) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856913489) (lf 130857453863016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112710479093893) (lf 1008913530995081268) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915996881045) (lf 7822230222052832739358) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 7674737322161552801800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135256306680024)) (node (node (lf 7822230218758660702340) (lf 17047249022) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058205) (lf 112161729380396) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 129753378816036) (lf 17114587295) (lf 17114587295)) (lf 3506497)) (node (node (lf 1288081174635470870) (lf 7896017195049270280216) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729259987013) (lf 109963242962996) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 118758262374436) (lf 15503777959) (lf 15503777959)) (lf 3539325))) (node (node (node (lf 9597689991) (lf 1080971123556745246) (lf 9597689991) (lf 9597689991)) (node (lf 3154436111) (lf 109961632350236) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 131955623329876) (lf 14295916691) (lf 14295916691)) (lf 1990771)) (node (node (lf 9597722761) (lf 954870336271843392) (lf 9597722761) (lf 9597722761)) (node (lf 12819161239) (lf 8855337962174994251806) (lf 12819161239) (lf 12819161239)) (node (lf 14564384981) (lf 101164465455116) (lf 14564384981) (lf 14564384981)) (lf 140204243140798)) (node (node (lf 10268893319) (lf 1144046257687216240) (lf 10268893319) (lf 10268893319)) (node (lf 12819226783) (lf 8855401020266358947884) (lf 12819226783) (lf 12819226783)) (node (lf 123709823844560) (lf 1507384) (lf 123709823844560) (lf 123709823844560)) (lf 3391829)) (node (node (lf 3557138469) (lf 8855337958876459368472) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874249) (lf 8855392017465150701620) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 7969930289725995352120) (lf 16040943819) (lf 16040943819)) (lf 900803493190197272))) (node (node (node (lf 10268778629) (lf 954857689941966892) (lf 10268778629) (lf 10268778629)) (node (lf 7583686701) (lf 8265096193911231774748) (lf 7583686701) (lf 7583686701)) (node (lf 134704470319301) (lf 7674512142180183867400) (lf 134704470319301) (lf 134704470319301)) (lf 16443547861)) (node (node (lf 945853788350218387) (lf 1080973874818842696) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953526425) (lf 9371909846634584522782) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 1163278) (lf 15101272217) (lf 15101272217)) (lf 3162383)) (node (node (lf 48929945346057) (lf 6641539518842936737816) (lf 48929945346057) (lf 48929945346057)) (node (lf 1614019) (lf 7896071250339426730030) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 118761215164496) (lf 1990891) (lf 1990891)) (lf 3539297)) (node (node (lf 15503515783) (lf 8265105198911463276568) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443753096) (lf 9371864829330008408128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307900154029) (lf 8781623064364780814404) (lf 130307900154029) (lf 130307900154029)) (lf 1080947480969371672)))) (node (node (node (node (lf 1335429) (lf 954870333855924252) (lf 1335429) (lf 1335429)) (node (lf 860169) (lf 94568469331996) (lf 860169) (lf 860169)) (node (lf 130305886822541) (lf 117661166649416) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735727) (lf 8560262142076933308496) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11610988683) (lf 900827139937992756) (lf 11610988683) (lf 11610988683)) (node (lf 64324987412501) (lf 7379481342685233922078) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 7231871349203642138632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783987)) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575901) (lf 7527136367765052981292) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 118757188632596) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 1286173) (lf 9371720692151699734552) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 8855401021365870575662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 8560036937906308562980) (lf 7986864231) (lf 7986864231)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 918841536971112478) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 7896017197248293535772) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353741) (lf 7896161338824648720460) (lf 132506252353741) (lf 132506252353741)) (lf 7584194665)) (node (node (lf 25840603750411) (lf 1144013272338382900) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 7379562407478526738462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 7969930263337716285448) (lf 48934106603593) (lf 48934106603593)) (lf 135255501242552)) (node (node (lf 17044108140563) (lf 1080980466318344259) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362592287) (lf 8855355984270085161004) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 107763280150566) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260741)) (node (node (lf 122058542669974) (lf 7379562404179991855128) (lf 122058542669974) (lf 122058542669974)) (node (lf 44535120453641) (lf 112162266251316) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 8560118003799113007142) (lf 132506789404873) (lf 132506789404873)) (lf 3441023))) (node (node (node (lf 10134610055) (lf 810742501865848876) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 9371846795140289593372) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 139652339056726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16309182643)) (node (node (lf 9530605704) (lf 1080971125838446656) (lf 9530605704) (lf 9530605704)) (node (lf 1107989974287270038) (lf 7896125284738862252062) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123709622509721) (lf 127552744914956) (lf 123709622509721) (lf 123709622509721)) (lf 3187075)) (node (node (lf 118208171532435) (lf 6420169582758764707864) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 9372026947921477763116) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942147) (lf 127556503011396) (lf 942147) (lf 942147)) (lf 3277145)) (node (node (lf 99517413499013) (lf 7896125281440327368728) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 9371954894725486215220) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194667) (lf 129754720993336) (lf 7584194667) (lf 7584194667)) (lf 918841536568459288))) (node (node (node (lf 900803497552822404) (lf 1008913530458210348) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 532525) (lf 8855401011470265925660) (lf 532525) (lf 532525)) (node (lf 134705007206597) (lf 91268592222216) (lf 134705007206597) (lf 134705007206597)) (lf 1103514964915290292)) (node (node (lf 46731190509587) (lf 13690830915) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 95669054717996) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 7674521155976508391444) (lf 778315) (lf 778315)) (lf 3277077)) (node (node (lf 48932092846101) (lf 86871619387416) (lf 48932092846101) (lf 48932092846101)) (node (lf 1613893) (lf 109962840309806) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 127557845188696) (lf 1990819) (lf 1990819)) (lf 3260771)) (node (node (lf 2617548809) (lf 6346391615862070296604) (lf 2617548809) (lf 2617548809)) (node (lf 1053954476615417994) (lf 131954281152576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 8781713136357328388164) (lf 130307497500845) (lf 130307497500845)) (lf 1143997876692082712)))) (node (node (node (node (lf 1335431) (lf 1144003926019784732) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 8855211860285916020764) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 7896161336625625464904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080995317913796782) (lf 130855843250256) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552835723) (lf 12080930868) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 7895990176750040891422) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 8560117987306438590472) (lf 135804116164807) (lf 135804116164807)) (lf 16577896681)) (node (node (lf 117110136316053) (lf 15033172003) (lf 117110136316053) (lf 117110136316053)) (node (lf 499765) (lf 8265006130714777223212) (lf 499765) (lf 499765)) (node (lf 8523604055) (lf 7969930271034297679894) (lf 8523604055) (lf 8523604055)) (lf 3506485)) (node (node (lf 103914386137229) (lf 95667712540696) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575462789314) (lf 7527136372163099492404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 8560118002699601379364) (lf 16577798375) (lf 16577798375)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 954852741804097566) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 7379562406379015110684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206729) (lf 8265105227498765598796) (lf 15101206729) (lf 15101206729)) (lf 132507192074449)) (node (node (lf 10671480971) (lf 918839882200670272) (lf 10671480971) (lf 10671480971)) (node (lf 12416606375) (lf 7896071241543333707806) (lf 12416606375) (lf 12416606375)) (node (lf 48934106505241) (lf 8707836055084459556872) (lf 48934106505241) (lf 48934106505241)) (lf 25502253116)) (node (node (lf 47830836371463) (lf 1008923977362178134) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341855) (lf 123156845821996) (lf 8523341855) (lf 8523341855)) (node (lf 193520556769360) (lf 130853024677926) (lf 193520556769360) (lf 193520556769360)) (lf 3375437)) (node (node (lf 303139) (lf 7896071238244798824472) (lf 303139) (lf 303139)) (node (lf 48933703852101) (lf 8855355988668131672116) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 7969930279830390702118) (lf 15638241481) (lf 15638241481)) (lf 734173610880778264))) (node (node (node (lf 13355901063) (lf 864785697394393132) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 8855355975473992138780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 8855401042256591503444) (lf 64327403610133) (lf 64327403610133)) (lf 7852679221)) (node (node (lf 13959807112) (lf 13422362691) (lf 13959807112) (lf 13959807112)) (node (lf 1515577) (lf 117658348077086) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 101164465455116) (lf 123709622493385) (lf 123709622493385)) (lf 3260675)) (node (node (lf 14429708439) (lf 85772107743256) (lf 14429708439) (lf 14429708439)) (node (lf 12953567420) (lf 7896017207143898185774) (lf 12953567420) (lf 12953567420)) (node (lf 1925349) (lf 1605700) (lf 1925349) (lf 1925349)) (lf 3490139)) (node (node (lf 810742502000967812) (lf 117657945423896) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107132035269) (lf 7896107289032050409536) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194637) (lf 8560181070686570725444) (lf 7584194637) (lf 7584194637)) (lf 954846689523949592))) (node (node (node (lf 13624254603) (lf 1144008871808360492) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 114358336749576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13798732086116386390102)) (node (node (lf 46732801155093) (lf 954875284275494988) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 8855220876281263800364) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 107762072190996) (lf 1810635) (lf 1810635)) (lf 3490073)) (node (node (lf 10330573028832560971784) (lf 8855148807692109463576) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681115943859833552900) (lf 112161863598126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1769560) (lf 7315693637) (lf 7315693637)) (lf 3195245)) (node (node (lf 860199) (lf 7379409283991684235292) (lf 860199) (lf 860199)) (node (lf 59928820162629) (lf 8855392024062220468288) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 8560226107782356140102) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 878296495806578716))))) (node (node (node (node (node (lf 548875) (lf 918823944650850332) (lf 548875) (lf 548875)) (node (lf 303113) (lf 8855148809891132719132) (lf 303113) (lf 303113)) (node (lf 12248998395249496195084) (lf 8855446067257749012544) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826438324271) (lf 8707908146763358076998) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 24740957888523) (lf 1008901984982138926) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308936883) (lf 7822194193255813709854) (lf 16308936883) (lf 16308936883)) (node (lf 48934106587159) (lf 1114120) (lf 48934106587159) (lf 48934106587159)) (lf 17114783975)) (node (node (lf 86321931657363) (lf 1008918479804039244) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 129752305074196) (lf 15101305045) (lf 15101305045)) (lf 3522845)) (node (node (lf 119309428007049) (lf 7379472332187444281368) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111478853765) (lf 117659421818926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 134156257230956) (lf 15638241445) (lf 15638241445)) (lf 3342703))) (node (node (node (lf 1335443) (lf 810737553727979550) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 95667980976156) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 8855446071655795523656) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 130856380121176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758603405) (lf 963869282075697204) (lf 13758603405) (lf 13758603405)) (node (lf 99517816152213) (lf 7379508364282998194206) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 8560172030501967134728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443580601)) (node (node (lf 6641530511650192507012) (lf 16107724912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953559213) (lf 7896107278036934131756) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 108862657576996) (lf 15101321375) (lf 15101321375)) (lf 3350935)) (node (node (lf 990895282651824268) (lf 7084360455804573614104) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1646665) (lf 8855301945472603127860) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 108862657576996) (lf 16040911015) (lf 16040911015)) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 963877533244899358) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 8265006121918684200988) (lf 3154468903) (lf 3154468903)) (node (lf 102158438002440724053245970) (lf 9372026965513663807564) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 132507124990160)) (node (node (lf 96217938911371) (lf 13087801408) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577405079) (lf 109961766567966) (lf 16577405079) (lf 16577405079)) (node (lf 12691792317210438565960) (lf 130851011411976) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1720444884026638398)) (node (node (lf 87421443301511) (lf 1144031961552699459) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564847) (lf 8855392013067104190508) (lf 1564847) (lf 1564847)) (node (lf 123709958095064) (lf 118759604551736) (lf 123709958095064) (lf 123709958095064)) (lf 3244369)) (node (node (lf 1400995) (lf 109961363914776) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 131953475846196) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 9002893914660080746552) (lf 16040960235) (lf 16040960235)) (lf 864774695835664408))) (node (node (node (lf 10268778631) (lf 11544059948) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959233624260750) (lf 131951865233436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308434414017740820) (lf 9372026976508780085344) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16443662549)) (node (node (lf 12013707411) (lf 963880284506996808) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 8855392005370522796062) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 118756785979406) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 31337759301653) (lf 9371648634557661675544) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 7527136368864564609070) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 130855172161606) (lf 1990887) (lf 1990887)) (lf 3440993)) (node (node (lf 6912598055) (lf 8265096191712208519192) (lf 6912598055) (lf 6912598055)) (node (lf 8560226109437932765320) (lf 7896125303430559924288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016382146554406048989228) (lf 114362363281476) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 963877532842246168)))) (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 7084324429206577840156) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323589) (lf 7896125307828606435400) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 129755660517446) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42334217805837) (lf 878307492533633076) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 9002749773083725561864) (lf 65426781003799) (lf 65426781003799)) (lf 2023655)) (node (node (lf 117108525670547) (lf 1144026463994478659) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 8855247897879028072492) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 6789140490831622602772) (lf 14832803997) (lf 14832803997)) (lf 3490079)) (node (node (lf 7969822186296669536392) (lf 7895981166252251250712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7822338331541218279556) (lf 7896161322331974303790) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 2015350) (lf 16443547845) (lf 16443547845)) (lf 3277173))) (node (node (node (lf 1409392645) (lf 900806791725080606) (lf 1409392645) (lf 1409392645)) (node (lf 7315234853) (lf 9371729701549977747484) (lf 7315234853) (lf 7315234853)) (node (lf 12396716473473078755400) (lf 123158993305676) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211049) (lf 130857722298476) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552966797) (lf 1080962877555081268) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 7969885227341442498568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135256306679992)) (node (node (lf 7822230220957683957892) (lf 963886874261880899) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992669) (lf 7822338316140471222316) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621446814) (lf 134151425392676) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3522881)) (node (node (lf 1288081174635470862) (lf 8264952076524132401176) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 40136939708425) (lf 7896107282434980642868) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 127554355527716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359103))) (node (node (node (lf 10134560903) (lf 1144003926154002462) (lf 10134560903) (lf 10134560903)) (node (lf 7449468967) (lf 7822320292945868685340) (lf 7449468967) (lf 7449468967)) (node (lf 16309215443) (lf 139652204838996) (lf 16309215443) (lf 16309215443)) (lf 7986913395)) (node (node (lf 14026924173) (lf 963875879145463872) (lf 14026924173) (lf 14026924173)) (node (lf 16577257623) (lf 9371846796239801221150) (lf 16577257623) (lf 16577257623)) (node (lf 119311441764505) (lf 107761535320076) (lf 119311441764505) (lf 119311441764505)) (lf 140203706269886)) (node (node (lf 118207768879239) (lf 1144046255204073539) (lf 118207768879239) (lf 118207768879239)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 108864805060676) (lf 827459) (lf 827459)) (lf 3424597)) (node (node (lf 3557072901) (lf 9371846792941266337816) (lf 3557072901) (lf 3557072901)) (node (lf 57730333745161) (lf 9371900851529957670964) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 114361557975096) (lf 16040943787) (lf 16040943787)) (lf 918817891967852568))) (node (node (node (lf 13490004101) (lf 954857684640227372) (lf 13490004101) (lf 13490004101)) (node (lf 532527) (lf 8855392004271011168284) (lf 532527) (lf 532527)) (node (lf 121510599237781) (lf 82472499068936) (lf 121510599237781) (lf 121510599237781)) (lf 16443547829)) (node (node (lf 1220629) (lf 1144024264971190339) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 9372026940224896368670) (lf 1581241) (lf 1581241)) (node (lf 14564270233) (lf 91268994875406) (lf 14564270233) (lf 14564270233)) (lf 3211535)) (node (node (lf 48932092846103) (lf 7084261376612771282968) (lf 48932092846103) (lf 48932092846103)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 127557308317776) (lf 1925315) (lf 1925315)) (lf 3162467)) (node (node (lf 1035923583015338118) (lf 8855401009271242670104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328511995280900106) (lf 116561118134336) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057823949) (lf 118760409858116) (lf 132507057823949) (lf 132507057823949)) (lf 1080971123154092056)))) (node (node (node (node (lf 1597573) (lf 963877533110681628) (lf 1597573) (lf 1597573)) (node (lf 7046897673) (lf 7822194192156302082076) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898132676) (lf 123158724870216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 118761215164496) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472331) (lf 918833290969448500) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 7527055295275178770462) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 8560036922513145774088) (lf 119311441748167) (lf 119311441748167)) (lf 16577880279)) (node (node (lf 117108525703317) (lf 14228676692) (lf 117108525703317) (lf 117108525703317)) (node (lf 532541) (lf 105564659515436) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 101165136543766) (lf 6510338135) (lf 6510338135)) (lf 3277107)) (node (node (lf 1279055281468375052) (lf 7084333434206809341976) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 127008023060679) (lf 9371909855430677545006) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 8707610890496253411364) (lf 7449927751) (lf 7449927751)) (lf 3277175))) (node (node (node (lf 11074084997) (lf 10940039198) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206733) (lf 8265096220299510841420) (lf 15101206733) (lf 15101206733)) (lf 7584194641)) (node (node (lf 25840603750407) (lf 1144013269854871604) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002839869819446395028) (lf 7527136360068471586846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 8560226073697495678984) (lf 48934106603545) (lf 48934106603545)) (lf 134155989614776)) (node (node (lf 17044108140551) (lf 1080980471888609364) (lf 17044108140551) (lf 17044108140551)) (node (lf 8523358271) (lf 9371864818334892130348) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 114360350015526) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293509)) (node (node (lf 122058542669966) (lf 7527136356769936703512) (lf 122058542669966) (lf 122058542669966)) (node (lf 57730333745223) (lf 7822338320538517733428) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 101166210285606) (lf 15638257865) (lf 15638257865)) (lf 3506559))) (node (node (node (lf 11208351879) (lf 810742495423397932) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 112160655638556) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 131956428636256) (lf 1744981) (lf 1744981)) (lf 1108019665060905138)) (node (node (lf 114358739894408) (lf 1144019866924638272) (lf 114358739894408) (lf 114358739894408)) (node (lf 1107986675349635222) (lf 8855355976573503766558) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384969) (lf 129751768203276) (lf 14564384969) (lf 14564384969)) (lf 3195139)) (node (node (lf 14429642899) (lf 6641530511643681980440) (lf 14429642899) (lf 14429642899)) (node (lf 106115624304824) (lf 7084360467899201519662) (lf 106115624304824) (lf 106115624304824)) (node (lf 548899) (lf 129755526299716) (lf 548899) (lf 548899)) (lf 3359067)) (node (node (lf 125906229502117) (lf 8855355973274968883224) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 9372026952319524274228) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742797) (lf 134152767569976) (lf 7315742797) (lf 7315742797)) (lf 10939990040))) (node (node (node (lf 1006739467) (lf 1080958479508570156) (lf 1006739467) (lf 1006739467)) (node (lf 925741) (lf 9371909845535072895004) (lf 925741) (lf 925741)) (node (lf 134704470204565) (lf 101164197019656) (lf 134704470204565) (lf 134704470204565)) (lf 2023543)) (node (node (lf 15944596496389) (lf 13691805772) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622745) (lf 7822203208151649861676) (lf 12416622745) (lf 12416622745)) (node (lf 190221820510282) (lf 90169885884436) (lf 190221820510282) (lf 190221820510282)) (lf 3277079)) (node (node (lf 48932092846089) (lf 7822131139562495524888) (lf 48932092846089) (lf 48932092846089)) (node (lf 46734412161093) (lf 7822320302841473335342) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 129756868477016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309923)) (node (node (lf 7046750245) (lf 6420178592157042720796) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 129755526299716) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 734173611149213724)))) (node (node (node (node (lf 1597575) (lf 1144000075715338268) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 9371720694350722990108) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 8855392028460266979400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788374702) (lf 8707908156658962727000) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10537246853) (lf 13087703092) (lf 10537246853) (lf 10537246853)) (node (lf 93089501971846011145191444) (lf 8264925058224903012382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068487) (lf 101164197019656) (lf 135804653068487) (lf 135804653068487)) (lf 16577798361)) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094009373) (lf 8855301941074556616748) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 118757322850326) (lf 6376054815) (lf 6376054815)) (lf 3522869)) (node (node (lf 103364630315148) (lf 7822203197156533583896) (lf 103364630315148) (lf 103364630315148)) (node (lf 963880284776317062) (lf 105565196386356) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 954849988058832926) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 7527136358968959959068) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16174948553) (lf 8855401037858544992332) (lf 16174948553) (lf 16174948553)) (lf 132507057856721)) (node (node (lf 11745222795) (lf 918841539252813888) (lf 11745222795) (lf 11745222795)) (node (lf 12416606359) (lf 8265006123018195828766) (lf 12416606359) (lf 12416606359)) (node (lf 53332287332425) (lf 118756383326216) (lf 53332287332425) (lf 53332287332425)) (lf 208914994790460)) (node (node (lf 10256777027746147745798) (lf 1080981569252753494) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1581247) (lf 131952938975276) (lf 1581247) (lf 1581247)) (node (lf 123710025179345) (lf 134151559610406) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 352291) (lf 8265006119719660945432) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 9371864822732938641460) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145161) (lf 8560262118987189125158) (lf 16175145161) (lf 16175145161)) (lf 711652308504789016))) (node (node (node (lf 13356032135) (lf 864785690951942188) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 9371864809538799108124) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 9371909876321398472788) (lf 64327135043605) (lf 64327135043605)) (lf 7852564565)) (node (node (lf 13959790728) (lf 13423370312) (lf 13959790728) (lf 13959790728)) (node (lf 4362543157) (lf 123155906297886) (lf 4362543157) (lf 4362543157)) (node (lf 15101272277) (lf 8707836057283482812428) (lf 15101272277) (lf 15101272277)) (lf 3293443)) (node (node (lf 14429642887) (lf 7822122132363240767512) (lf 14429642887) (lf 14429642887)) (node (lf 12953567416) (lf 8264952088618760306734) (lf 12953567416) (lf 12953567416)) (node (lf 1990885) (lf 114362497499206) (lf 1990885) (lf 1990885)) (lf 3539291)) (node (node (lf 1026919682631049378) (lf 123155503644696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455598217) (lf 8855337980866691924032) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584194605) (lf 8707755023276515573828) (lf 7584194605) (lf 7584194605)) (lf 954870333587488792))) (node (node (node (lf 11476787339) (lf 864786796906020910) (lf 11476787339) (lf 11476787339)) (node (lf 7717953587) (lf 6641602572536254922782) (lf 7717953587) (lf 7717953587)) (node (lf 9002984002601856041108) (lf 118756383326216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1684411689229664342)) (node (node (lf 29139004465157) (lf 963882476215304227) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414164371881738282) (lf 9371729710346070769708) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827027) (lf 108861583835156) (lf 1827027) (lf 1827027)) (lf 3375389)) (node (node (lf 84122774184073) (lf 9371657641756916432920) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747322053) (lf 7896125293534955274286) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 129757942218856) (lf 7852564549) (lf 7852564549)) (lf 3260781)) (node (node (lf 3825524745) (lf 7526983236581629083676) (lf 3825524745) (lf 3825524745)) (node (lf 44535388872717) (lf 9371900858127027437632) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 114362497499206) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 810737553593761820))))) (node (node (node (node (node (lf 286739) (lf 918820090991370268) (lf 286739) (lf 286739)) (node (lf 860197) (lf 9371657643955939688476) (lf 860197) (lf 860197)) (node (lf 12249124496039062568972) (lf 9371954901322555981888) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826438291503) (lf 8781695123058330501190) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42333143932939) (lf 1080959579020197934) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466515) (lf 7895981169550786134046) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 6125057697579801018376) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959)) (node (node (lf 99516071190675) (lf 1080976068271767619) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564843) (lf 7822230229749414133804) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 130851816718356) (lf 15101305037) (lf 15101305037)) (lf 3359007)) (node (node (lf 828746454143238280) (lf 7527046284777389129752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377247941) (lf 123156980039726) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1933420) (lf 16443613413) (lf 16443613413)) (lf 3482023))) (node (node (node (lf 1597587) (lf 810734798842003486) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 7822203199355556839452) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192781) (lf 9372026963314640552008) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 134154915053656) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13758734477) (lf 963877534721294388) (lf 13758734477) (lf 13758734477)) (node (lf 103916265447589) (lf 7527082316872943042590) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 8707745983091911983112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16443449529)) (node (node (lf 7822122132367603810436) (lf 17046986878) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953559197) (lf 8855337969871575646252) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 114360215797796) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 1302559) (lf 7527082313574408159256) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 9371810779537410097204) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 8560262117887677497380) (lf 16577781959) (lf 16577781959)) (lf 3473789))) (node (node (node (lf 1543626759) (lf 1008895937332641822) (lf 1543626759) (lf 1543626759)) (node (lf 3154468879) (lf 8855301932278463594524) (lf 3154468879) (lf 3154468879)) (node (lf 14430150867) (lf 117661971955796) (lf 14430150867) (lf 14430150867)) (lf 132507124957392)) (node (node (lf 96217938911367) (lf 954868679756480547) (lf 96217938911367) (lf 96217938911367)) (node (lf 12013854871) (lf 7822320294045380313118) (lf 12013854871) (lf 12013854871)) (node (lf 123709622509781) (lf 134149546344456) (lf 123709622509781) (lf 123709622509781)) (lf 140204243271902)) (node (node (lf 10671562903) (lf 1080987066810892384) (lf 10671562903) (lf 10671562903)) (node (lf 1564831) (lf 9371900847131911159852) (lf 1564831) (lf 1564831)) (node (lf 123709958095056) (lf 127555697705016) (lf 123709958095056) (lf 123709958095056)) (lf 3293523)) (node (node (lf 1466531) (lf 7822320290746845429784) (lf 1466531) (lf 1466531)) (node (lf 57730333810761) (lf 139650057355316) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726091) (lf 107764488110136) (lf 15906726091) (lf 15906726091)) (lf 878307490654584856))) (node (node (node (lf 13490004103) (lf 13087637548) (lf 13490004103) (lf 13490004103)) (node (lf 385069) (lf 139648446742556) (lf 385069) (lf 385069)) (node (lf 119311307530437) (lf 76974940848136) (lf 119311307530437) (lf 119311307530437)) (lf 16443662517)) (node (node (lf 14161191059) (lf 1008916280780783688) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 9371900839435329765406) (lf 12416622745) (lf 12416622745)) (node (lf 15101272265) (lf 127552879132686) (lf 15101272265) (lf 15101272265)) (lf 3178765)) (node (node (lf 48929945346069) (lf 6346391613663047041048) (lf 48929945346069) (lf 48929945346069)) (node (lf 614467) (lf 105564793733166) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 134153707094086) (lf 1892547) (lf 1892547)) (lf 3490145)) (node (node (lf 11745419399) (lf 8855392002071987912728) (lf 11745419399) (lf 11745419399)) (node (lf 8560262138234951729288) (lf 8265060184905422045248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873101) (lf 8560262135479863541828) (lf 132507057873101) (lf 132507057873101)) (lf 1008913529116033048)))) (node (node (node (node (lf 1138821) (lf 13087506460) (lf 1138821) (lf 1138821)) (node (lf 466953) (lf 7379472334386467536924) (lf 466953) (lf 466953)) (node (lf 114912724033677) (lf 8855355999663247949896) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 130855172161606) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797121270128132100) (lf 900818892459933748) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638579221) (lf 6641611579735509680158) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 90169080578056) (lf 65426780905495) (lf 65426780905495)) (lf 2023639)) (node (node (lf 117110136283283) (lf 1144026468625399884) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575925) (lf 9371756731943835041836) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 8707691946493453205524) (lf 14832738461) (lf 14832738461)) (lf 3522847)) (node (node (lf 972878684850667656) (lf 8264916047727113371672) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8412634141899923931268) (lf 8855392014166615818286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 6789149506826970382372) (lf 16443547813) (lf 16443547813)) (lf 3162487))) (node (node (node (lf 4630814725) (lf 918823944785068062) (lf 4630814725) (lf 4630814725)) (node (lf 7315234829) (lf 7084360458003596869660) (lf 7315234829) (lf 7315234829)) (node (lf 132505178579145) (lf 131955086458956) (lf 132505178579145) (lf 132505178579145)) (lf 7584211025)) (node (node (lf 7527046286980775231620) (lf 1080962874132160564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 8855247890182446678046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 8560181037701221892104) (lf 1777753) (lf 1777753)) (lf 135256306548920)) (node (node (lf 7822230220957885309060) (lf 963886881576763476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864795044384964764) (lf 7896125292435443646508) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843297) (lf 1343524) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 104464276177038) (lf 8855247886883911794712) (lf 104464276177038) (lf 104464276177038)) (node (lf 48933703852103) (lf 8855337974269622157364) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960349040712) (lf 129753378816036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 1144001175226966046) (lf 11208302727) (lf 11208302727)) (node (lf 7449468943) (lf 7896107269240841109532) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 123159664394326) (lf 14430134419) (lf 14430134419)) (lf 16577896691)) (node (node (lf 14026924169) (lf 1080969471201902627) (lf 14026924169) (lf 14026924169)) (node (lf 855785096216887446) (lf 112160789856286) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709622509769) (lf 108861046964236) (lf 123709622509769) (lf 123709622509769)) (lf 1148553160883421374)) (node (node (lf 14429659287) (lf 5829873772398985314328) (lf 14429659287) (lf 14429659287)) (node (lf 17114325151) (lf 8855446056262632734764) (lf 17114325151) (lf 17114325151)) (node (lf 843843) (lf 114362363281476) (lf 843843) (lf 843843)) (lf 3539285)) (node (node (lf 55528894275589) (lf 112160387203096) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455614661) (lf 8855401024664405458996) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458493610) (lf 118759604551736) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 918823944382414872))) (node (node (node (lf 110511187370117) (lf 963864884029186092) (lf 110511187370117) (lf 110511187370117)) (node (lf 925743) (lf 9371900838335818137628) (lf 925743) (lf 925743)) (node (lf 134704738771141) (lf 7674521149379438624776) (lf 134704738771141) (lf 134704738771141)) (lf 16443416757)) (node (node (lf 15944596496403) (lf 1144024269602144328) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515673) (lf 7084333445201925619756) (lf 1515673) (lf 1515673)) (node (lf 8265118743802991411352) (lf 127552879132686) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3244303)) (node (node (lf 31337759285257) (lf 7379409281792660979736) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 8855301942174068244526) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 129756331606096) (lf 1925283) (lf 1925283)) (lf 3195235)) (node (node (lf 319525) (lf 9371909843336049639448) (lf 319525) (lf 319525)) (node (lf 15772262603) (lf 117660629778496) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 8707908145663846449220) (lf 132507057823917) (lf 132507057823917)) (lf 1143997876691820568)))) (node (node (node (node (lf 1138823) (lf 1008913529384468508) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 7895981168451274506268) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 131954818023496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452463) (lf 127557308317776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049483) (lf 918833285130903604) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864357) (lf 95668115193886) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 91268592222216) (lf 119311441748119) (lf 119311441748119)) (lf 140204310323415)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074925) (lf 7822284272944942678060) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 118757322850326) (lf 8523620447) (lf 8523620447)) (lf 3391797)) (node (node (lf 156134677913620) (lf 7379481339386699038744) (lf 156134677913620) (lf 156134677913620)) (node (lf 118210990497927) (lf 8855446057362144362542) (lf 118210990497927) (lf 118210990497927)) (node (lf 108203214782563847118569510) (lf 9002758795676143108132) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3342711))) (node (node (node (lf 13221568645) (lf 10603749406) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 8855247889082935050268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948557) (lf 8855392030659290234956) (lf 16174948557) (lf 16174948557)) (lf 132507192107241)) (node (node (lf 9961448981879698046982) (lf 900825483422752832) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857884217955877012) (lf 105563719991326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 114358336749576) (lf 53332287348809) (lf 53332287348809)) (lf 25502318700)) (node (node (lf 47830836387863) (lf 1144030862041055299) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243487) (lf 116559775957036) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818520) (lf 127554489745446) (lf 193520556818520) (lf 193520556818520)) (lf 3244363)) (node (node (lf 999903581552427150) (lf 105563317338136) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 48933166964745) (lf 7896125296833490157620) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145189) (lf 7969876236634862157862) (lf 16175145189) (lf 16175145189)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 878300894926897196) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 7896125283639350624284) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 139653010145376) (lf 64327403610181) (lf 64327403610181)) (lf 2007157)) (node (node (lf 114358739894408) (lf 1144021520621748288) (lf 114358739894408) (lf 114358739894408)) (node (lf 1107989974287171734) (lf 9371864810638310735902) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441666201) (lf 7969732107153134878732) (lf 119311441666201) (lf 119311441666201)) (lf 3219847)) (node (node (lf 10671546503) (lf 7084252369413516525592) (lf 10671546503) (lf 10671546503)) (node (lf 106115624304824) (lf 7527082325669036064814) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 130855037943876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835)) (node (node (lf 125905692565637) (lf 9371864807339775852568) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 109964048269376) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742765) (lf 7674737355146901635140) (lf 7315742765) (lf 7315742765)) (lf 10201096216))) (node (node (node (lf 5033287691) (lf 1080971124496269356) (lf 5033287691) (lf 5033287691)) (node (lf 7583834157) (lf 9371954881531346681884) (lf 7583834157) (lf 7583834157)) (node (lf 9003002018649834406084) (lf 107761266884616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69826975260759)) (node (node (lf 29139004497941) (lf 954875282128011340) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 7895990184446622285868) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 91269397528596) (lf 1827037) (lf 1827037)) (lf 3326231)) (node (node (lf 10330573028832560988180) (lf 7895918115857467949080) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681079912863791333380) (lf 7896107279136445759534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 130856380121176) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 466983) (lf 6641539521041959993372) (lf 466983) (lf 466983)) (node (lf 59928820162635) (lf 7896161332227578953792) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080994218402152620) (lf 130855037943876) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 878288799225069596)))) (node (node (node (node (lf 1204363) (lf 1144021518205829148) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 7084333436405832597532) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 9371900862525073948744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144046262788341934) (lf 8781695132953935151192) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11610988677) (lf 954862082686738484) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 8855220868584682405918) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 7305793433487435923464) (lf 122609976533143) (lf 122609976533143)) (lf 16577798329)) (node (node (lf 117108525670533) (lf 15033983072) (lf 117108525670533) (lf 117108525670533)) (node (lf 499757) (lf 9371810775139363586092) (lf 499757) (lf 499757)) (node (lf 8523603999) (lf 91270471270436) (lf 8523603999) (lf 8523603999)) (lf 3359035)) (node (node (lf 120956816359564) (lf 7895990173451506008088) (lf 120956816359564) (lf 120956816359564)) (node (lf 1035937878814244998) (lf 7822284277342989189172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 7969876235535350530084) (lf 15638257831) (lf 15638257831)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 954870333990141982) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16175079633) (lf 9371909871923351961676) (lf 16175079633) (lf 16175079633)) (lf 1085498367919587536)) (node (node (lf 10671480967) (lf 12885426211) (lf 10671480967) (lf 10671480967)) (node (lf 12819308711) (lf 8855301933377975222302) (lf 12819308711) (lf 12819308711)) (node (lf 53332287332377) (lf 8707908112678497615880) (lf 53332287332377) (lf 53332287332377)) (lf 2089087)) (node (node (lf 87421443301523) (lf 1080981565829988419) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953575599) (lf 139649520484396) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 1359910) (lf 123709890961617) (lf 123709890961617)) (lf 3490125)) (node (node (lf 417827) (lf 8855301930079440338968) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 116560312827956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 8707836071577133973542) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 774708756306296856))) (node (node (node (lf 7305658333200028598407) (lf 878307491996762156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 116558702215196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308436063486623812) (lf 9372026969911710318676) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7852564533)) (node (node (lf 1543675923) (lf 954873077803057219) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 131951999451166) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493337) (lf 127552744914956) (lf 123709622493337) (lf 123709622493337)) (lf 3416479)) (node (node (lf 7895918115861830975622) (lf 7895909108658213191704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953551032) (lf 8855247898978539700270) (lf 12953551032) (lf 12953551032)) (node (lf 1876163) (lf 118760544075846) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 1026915284114751620) (lf 131951596797976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 9371846814931498893376) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693645) (lf 108864805060676) (lf 7315693645) (lf 7315693645)) (lf 963853888912646168))) (node (node (node (lf 13624270987) (lf 918829986596020270) (lf 13624270987) (lf 13624270987)) (node (lf 11289920812058490978322) (lf 7084324430306089467934) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002017000365523092) (lf 127552476479496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 46731190509573) (lf 963882476215304259) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 114359142055956) (lf 1827019) (lf 1827019)) (lf 3391773)) (node (node (lf 101715094462601) (lf 6420241640352802766872) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840344261) (lf 8855355985369596788782) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 130857453863016) (lf 15906709733) (lf 15906709733)) (lf 3244399)) (node (node (lf 7046897703) (lf 86871887822876) (lf 7046897703) (lf 7046897703)) (node (lf 59928820162573) (lf 8265105220901695832128) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994217999302828) (lf 8560262136579375169606) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 878300893853155356))))))
set_option maxRecDepth 524288 in
private def p32208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c39e45978f32165a38cc7990e311c563d1871485fb1e8c17e47378f5e1cda13fc78104fd1d5e3c0879487db1e4c1f647458f261d12368c79b0da1165e3bb85968aaf1dd42ab47558ee6155a3a3c7710aad13d63ae84f48e731d6427a47378eaa13d2390c75b09e91c563ab84f4888b1d1c22243ed8e6e0fb236dc73907d90bf639082fc84ff1c5413f400b8db6002a36cc6d900151b46368800a8dbb1b740054f5d8a123baa781c4c71e050ae61b682b883c707040f1449786e2125a761c36f1d851b5e1b586d69cc30cfc7304eb786d63ada75ac59f1d69088e0e2822287e70dbc1f941e1838207820eec1c103b9077e0e081de871b0dac1c6439386d60e4a1d0c36d0741114e1b8845283b707040ed4f5b86421ae21c7c36b071d0e2e1b5838a9e7f169c79f4f5986923b2a74dc36b1d353d5e207838e9eab0c2418382d09ea7111c2514241827e00a211dc23b060609027a8c68f0d613d3e076818a9e9b0f4c7484f4b80a23a0a7a4c5a31d213d1e2e285f49e4316247904e4f868a393a78dc03700e50aee15d830a9d73149c75c46f79e361bda7a2c04f00e517fe28785fe88bf117c3b1874b8f461d2a73fc05d1cfd3d0e07385029e8301ec2814f3180ae3a0a24ec1831e61126e24e849a88d311a42814f3f86da016c25083a09d7f142c23d479d8b3a0e7e1b68051073d1dbe28b8ebe800f164c2e0867d0f221e5c3ce87250ede1bdc2ab800702791dee3ce877a8dd71e6c375477f8f261dfa791c22f0af610047914f3d843e096a79dc5230a8d1c7e3d7871f05f93ce639286f69e6f15ac30d4f3589da063a799c36d0b3a0f641cf44818d1e0b5223ec47d09f21202798c03300e53cbe34784a887230dac1c84f2d8a1a067a795c55b0c353ca628084ff09453c9e184825a9e4b0c0c12d4f2186d600f47904f238b82179215ec2bd06153c86209838e8937126c2814f1f8cfe15d278ec3d10b7d3c6e39287969e331e743b785568f1f1e243cd878e9e2f171430d4f158dfe1c22789c22106153c461a784ab8a5606ca1bcc3630afa115c1bc44a9895213f42554e8d80ba3a32787c447094d187e1b5861e8303060416bc04d00e50b5616a830505ad3c3636586208ddf1e4c3774f0b801a057a1cdc36d07351bd63c086f48573015c1cf42b585720c0415a4f098a2e0cec783c6c31e0b1c340d54f038a0a3c0629085429dff052429484a69dfb0454286847a9df70c5418f8afe9df313dc1a486ca82eb05d467c81711a8905d60b781751a013abe3448eae9a433be46908d290412351a690c20d042a348277ccc7f18ea082c6384ef79b1634bc14d8d0a9deb070401d81da9de7038c09244398872139c2a445ff803e026472445fb8bfe156c2fd41e38b22078a778c345059d3bbe071815e8a97038c09545498a9613dc2a4472385fa1cbc3914eed859a1ac2775c5250a853ba622486549dcf071410d80289dcb0cfc1aa4ee3803615d23c6c7810f193b86140830a9dbf070c2d28574892f03a424b84529dbb117c3d0c7a50e9b1e643a6471383761c4c0e846df8f421b7c76dc7630a6d3b66189835286ef0d8c1bb4ed79dae34dc0f78d289daf081c0fd8d1e9dab03e467d4ed38ca2140a768c0e3024d3b3e295834f0d991db61a3876c9d9b142c1be84169d97149c34c86ca9d931b2416182629d8f16f421786489d8b0c7c2f186ba8e171d9c3b4872a8dc312f4299449389260d7e370870a825f14dc22d8196825304a4008812e86bb0d7c17f835c8daf01041c646d580161b5c36a4ec38b960fca1d1c05b07453b0633f86cb09fa195275fc5391d7b1b1475dc7ad0ec11be63cc86f887470db425085a707453ae61a686ce9d6f160c1c54eb58b0a16fa0f6c1c303d93ace0e185ab03d93ac617786b29d5f0d24364447388d611cc2814ead8386167c0f64eab85120c2a754c50b08353a9e33786b09d4b0a041684ea3808204aa750c4470a053a7e1e88e989d3b086411b4e9b8b22010c1c747118f3a1c4274cc59d1d211d4e3c08752873b0db41ce4e9186da0e7a746c36d1d211c1e74687069d2f18041304e958ec214e2749c5c50c313a462d5839e9d1f0cb47194e8d8f5e1d82745c11f021a00a2744c109023200a2743c21904c138ce2868e329d0b142c23c4e8386da0e8a740c7510a7139fe1b685ab07451c76193835a8dd31e4c37446f38f021bca372c6e50e3939f637f87628ea339043b146e18dc21d4273dc50f0e6b0c9c0d147138e6a1d7c3894e79864a396a381c50f0e0539de7368e758b8a17da739c7190f321e92738c21904b939be2b2856b0c3139b62ac855b0c3139ae37187a89cd3020c2e88e5a9ccf048c1c484809ccb0c747284e638f5a1e7a730c32506a90bc61788e369cbf0b6418482649cbb07140e3830a9cb7086411e4e599c960d4a72bc7290dff1e8c37f47178f461c5a72ac36f06e2140a729c0ed0cae11ea728c5dd0d75393e1408e4d84320ca41854e4b9c821ca2724c1a3033e0cac0954e47823606423b6c1470365187e2c683908c3b18742b1861e8e5b1b9439646d38da61db42ab4e4581c600a2721c44708f539063d187a09c7f1c9c71ec7af0e0d1c363da87690e191eb63d787ac9c77020c11e4e3986020b4271bc32306a938d619482388e0702b419681a28dc71b8c3814e33822a0682718c313032d38be28c83330355) (ReplayFast.packedGroup 6 0x43b619086baa1d738fc1a94eb380ba3aca874c0f917051d7e3af8102a1cf1a1c25150db8b1200dc1ee90daa11b03ec84650e58afe3de42df50e380823bca870c5c51dbd437e2c490daa1bb074c11b50db881a0e3a86cc5630bf9435e31e85bea1ab01d404750d38a324272868c33306a5433e09b81a8a19b02340cc50cb8c223a422f3c5e70bda15d2864c5890b0e11da863ce590d754316294868f02b6129a861c5cb0a054306286807f0a053e4e0918f92a17f10bc1c083eaa17b054c0ac8028a177145c38a50b9888e132423c50b7843e098285ac36b06de1052859c3470a52056c0d950b18a2a145c60150af87d60f8c2ce8e82a15b0d1c0a381aea15714a40a481b0a15314a40a481b2a14f0d1c0ab81aea14b39f429c50a38b660e541f050a18156069284fc50109fe129a84ec1ad21371c1c29b5099899a420284bc5170a322b0284acde3196a0eb46fd50938106424605880d8a11f13fc20d8417008240da846c6610d7a1e84845c443096a118a844c113056915ae2b5867284c70d34765425f84c60c1c12f5087822a3cb2836c32b20d942168038ec4a0f7184c83d5083a06a1aea838c69920e1420608a8478a0ff3d5412e507d829a063a83dc34d0d9941e6052819ea0ef13ac81342f186860bc283ac44f01d5418617b9060a0a7414c3d250738c0641ba838c14f05a541be19d851f0d890d661a18358a0db044c0ce501581da4052835c33f05e13fb618e8fed0cc21c143d5905c9d2f02c474b506985e60d62833c58b03b9419634486caa0c70c9c7fe4fe58a0a3f92830c32706b1417e0528e7aa0bb178c35e505b8c263aba82cc4eb0a91415e2908546a0ab137481350538e9a118a778c1e71de117a62f785e90ae9414603580dca09f195c7ad504d866a1b0a825c4351fbd412618d86610d71411e19680a3033a041408880651dce40827a7c1311e9d3dd621a8f74a083027c820504584320d3413050438c061b12820c093005140fe14082b2a07b13fc20d503b87e2106c81cc417206f16241c850358e421ea2819c67502620b52818c50108351c963928402a05f046c23d502d8a46151214fc31b053e1ae2815c58d071d409619690248e9f112c07546e58e9e1b9415050298e0a1d3a813c43f0a9140962848fdca043028c0ce90210479408e80f8236a04308dc088901f8b16078280ec3210ba21aea80dc113056540661928feea02f111c25250158cae0aca809c0a30339404629084d30a891d163a2841aa01f03b415a500d82360aca805c2f706b9402602580c8a00f1ea439f8532a00b0aa4801c03f03c140062f880a704793ffe292876c9ffb0cf417683589fd70d2c7f54ffb86761b0c7fcc70d035939ce07b8196853f39cc14f4ff78a463fa27fac12103413fce39087b49fe3148426885449fdf0cfc1ad4fe58a423f927f6c317011a04040ca4fe989ba3fa27f5c0c30ee93fa628285449fcf0d0c38e4fe5898e15127f1c0c304c13eee7368fba9fc3169c1cf47258e4a1ea27efc3f30a053f7605181a29fb70cf471bc2e51c6d3f6601f81da9faf0bb41ae4fd5826219d41694fd38b0a077239ac5090e693f4628481a29f9f016c1ce4355867a0d520bec17d1ddd3f362c28fcb806a077a3aec3d90eb939160298e449f9317341854fc78a5206ca7e2c5230d953f0e02b8f4884b3015412c4f378aca3cda7e0c63b0b7d3efe01d81de9f7b163c0ee4fbb8b3216fa78ec5831e3912662c884989f7314a40da4fb7807e163c15681e09f6b00f41c6449f893e3a0a7d9c59100860e4a761c07b1d85088e111830a8b9b17341114fb18a06039c229449980860e4224ac499092a140a7d7c58307b61d62733c0411ccd1d6601e87589f4f160c7d34e9f80ba3a7a7d6c05b1d313eae1f785ce9f530a041694fa787a20e3a7d2c6d11f471b9c0474fa18b1e07827cfc281068a0b4a7cec4f7094d3e6e1948e5a9f33029c20c4f97828603aa7cac04d02fe01ca7c8c035009e3e427c9c66f08f93e462cf85851f1f07b40f08e4f03bd3e362c881e09f170c1c11e4f898b22077a7c3c03503b53cce0288f329f0b044c7c1c32b083f143c0d04419883213ec20f425984b21d9a236c34705a511a6236846886ab0bac1aa4f818a6e1c543b14f7f85123ba27bec2210ae91d063a0842a9ef7093c304447588ea0e4a7bcc5630be93dde1a0835a8dd707ec6d340b78dd602da7bac5070a813dce1a4830a9ee31bfc7184f6f8606068a7b6c7370df93dae2d18e829ed30d3c29581b49ecf043c0754f6585fe0b6236cc6d901713d8e01b8f618b060e3a7afc32703413d5e1a081ae8ed31da46cd81fb1b1d1bbe287819e8db31bbc36c4f238a163b2623c8501082d1d1627f85428e631d143984e6788ea187a72fc05107391d76028875c9c7314ac0db47af87e202023d1c3451cbd0e862d183a08f3738e41ab4799844e0a3c17e47958d6a193c35947938b120e3a3c3c34505a11e0604880288eef0d1c3bac52503691dce284819e8ee3148c28385468ed308440fb8d928ecf16940f6475f8de6002a2d5c5ab07411d762ce83a08eb70d24764475986d63d5a397c6291e4507462858e66837706ec0e8437b86c60dea387c72f0e1d1c1639787048e431da4390473f8ed21d9a392c7690e7d1bee3b486fa8de31c9437844458ebe111236dc75f0db51b763af86dc8e7b)) (q (ReplayFast.packedGroup 6 0x3a12918c1571de148be2c385f6a45b04740ecc1d90569471e8e386c49ff341bc19d851f1ff148ae157858f03bd48a6140866d0cce450a913c4470992142c1be8476a44b055c0a88028a447142c7215221807200ec15a521f8a163a8290ecc7f18e607d463845cd80fa1732850c50f0656428290dc6f902ed475e1a391d69207240c4828028824319bc28681209f7f163c7df82ae9fab147c19d8e3d0f5a3f52832c34920c9163e157858f0565486628d8c4ea29f0a048a744938a3a12d424941218242390a90bc5db0d7908a611482fca42b0ac42c58872a42710bc31f52118f5a447a721c4cb1c85483e29481b6a41b13b42de86b4a417392c7ad51f38a16105264ac6e30f69324638291f2990f46e4169420b9922321c1058c94a3d747ac63a8d310402351a8f6c59923d9482672b83528b6716cc32152078626481607c8196a407052c778520187263ecc01e8236a3ff159c2b68618a3fb005401381269e0f147c19d828105a247d433a81311e0d324e0fb8c929293113434086671291124e22184929e0b0cec28f8f0520dd47ee6608207191d47e626c84a8a3ef0eac655470d86761c328ddc321237547d614082cea3cf020c8f351f38f561af28f8c1b300a606d28f7c329023a02a40ce51ed8b361b3a8dcc5a9237147ae8f581ff03fa31fa8f5cd37042a31ca152c2a5061547a6076818c9b6b36d464b82091b31479e3719134a3cb1b0c80a87b0a3c70a0434482d08e1b086412d8e7101621804878870d20dd47863449102a3bf116c35c51dd88ae371a8edc51b208547661a58e4ca27717bc89d51d78d1e056c16951658a1a45928eac3ff0d75474e18a86b8a3a31a6436751cf8c3a36228e6c66f2397046c15a51c98be208ea78dcecf0c163c6a8e3d15f0f6d47160a683970951470e09882ce9fab447c7ea81aaa38313e4280841ca37f13b40c65183838e460a74bd06f1d2e43c28dece6b226946ee72086ff226a1aec04185d11f3540f627b903ca37301540f651b7843a0c2a8dac32903aa19b415851b38c02190a8c2c5bd230909060a28240a36319d4357517f815a45fa8d7c13f0e9d46b626684471df909ee13d871ea3570cdc0d651a99c821aea8d3c2831c99468e19091a3032d469626b818e818f16ec33686b0818b031c06250a1823a42828d1ce6b1eb5468632b86b8a33f0dfc20c519d8a561db2771c10b023a00a276fc349050216f47608eaf0d1246043598f590c16183c88182d105a613b47718edf004e057a8cdc4f7034946661be8418a32f38fc0d6519586620ccc54e519386520c2415282369e5715647955191810644d28c7c5a5231b01640f6518b86fe3d2a8c4c30906063df28c3c30906060ac2062c0c500512526142865490e70ac4159803f03bd21c643888730ae9251e4a389490ae92cc62ee8b309d830a143338ec0a30b13b43584eb98d0e3ae28c1c2830051460633686aca297142c1be914b08ed45fe28781a4a2fb3d2c00680371d060fa269acd6d1a4e07d469a4f7d9cba3df4185517b8b7a191a8bcc285061545de1b5836d07c108fe11f82b6a2eb0c2c72e9173843a15d28b8c1d5047545be01e8392a2db176c6c34f4b87d63d2c1f0516b83a608ea8b4c37d09c611f2151c2a30615459e295834f0d9d459609081a485530ca428780ad034a0aa411d51638c2e15d2894c50d2251458610e8faaa28b13848a2515f8e5a0d4a8aecf5b22b703b48acc65708f942062719080a2af14740d65155866606b28a9c32d015a08f28a8c6151f55453e1a3830aa29b04c40c54ff586563fd28a5c501082945262ed86baa28f046c23e514586fa11f28a1c575227e07a416851418bba361a11fc309047d44fe341868d0ae911b6140846ca27b0cac0d0513b8652075410c8238a27318343088574a08f444482351278a1a449a89bc315218d17fe00785fea0870ce482151138a1a444a838c34920e1423618d908ca133111c84c50cf8a3a433a7fdc51f1ff5406e195901a9ce70c64739444586d2111213fc1bf04fd0fb61b383ec8db70d9c36d50cd863a433288fc51f223d44062729100a26b0c840cc4f1d8b3a3c7224fc5a3093d05f6026817ca0bb0c7c82e4fdd865a3f727fac50d1fe944ce1a087748b2b18a42ca824f0b821822898c3271c6511d62c684749f13010c7c44f6387be3d8a2d5c05d0b55078e02181e2a25b0cec71e87ad225944be1a090a8a25b147c88f81ab0cea04c4253512b884e14e2790ce9b1e4208da894c1a1034601e47455127a1ea162c0f09125823e0692891c51f0f3e38f43d681ad2243093c837511f86761b0a80ac3210dfe39040cb90151eb5447607c911b8642065a88cc41508321404041847f01da065288bc6830d1a179a88ac5170a6d444e090866f08f54446051906ca21f0294843510d8d120b4a885c5150a6d124e24981aa8ebf01d4016875ea213147409b81aaa20f14dc882cebb0d85440e295834f0d95440627b84fd205f19bc81750ff828e0d1c16750fd8a1e068a87dc34d0c261b2278fc6851e3d3c6e1a7852b1d9e1b2c3078f1e9c730d3c71c4411881610442814475808211d21eec3dd1e351e761ef879ca1f3014c0644ee3803a3b8a86fc3db21bd3a0674086baa1eb00ec87a50f7829e062a87ac58b046a077a879c42916e543c628f81ac8e63003406443778e620dda877c0550191) (ReplayFast.packedGroup 6 0x145c88247138a1611da1bdc02f08ae0a5c1bd42099b4608246e3437b8e260dea9afc04f03d94d7634785aaa6b7373c6d582091979491600c9244a6b31a7c1ae5357814e08ea9a9c50526a54d5673e8534a6a711dc27e8544a6a336941d48da2a69f1d447ad534d85ee483278ad11b1e2a06aa9a5ce731e2a44229a4c517062a0cd429c87610ec61dac3d68e410e5a413435c83530cea195c16d86b0a01b0a04173900c8d930d3436453478b3a0e6a9a2c4e10b6a0f82829d0490cc2414a9a1c319032d4d0602a8eaca4330ce488351e385d2478a76fc2e91dbd42062869080a35f145c90c5151821246ba7bbc22122a111461928f7685170a2c228449f80b6127a841c315210540861969020a67f4cfc5ec84bf13654cfe26184bd137136c61898db0a67b1a3c25151238662448a75ec5171d7a14da99dc9cd096e27ba651cca3077a32e299cc31f0d714cde18e8198a66b053c7975333992a38c2998cec514193e5e7cb88e5096223828d4c3152351473617a91cc9f2f12dc25e892e9b6348240cc4c99820e3e5a649cc931b6207e464c4c93841e324a997c5170a321454575532d8b1a0e4a995ce6b1d894ca619991089c77405489a83091c753b661998ed8a64f3f543cf4c8986761dba209c413191108fe11f838ca61b3764651930d19714c9628084fb08f54c8e18e8196a5e74bcc3da5105a20a14e2990c30505fe0ac298fc11303214c3e0e0930ea63b138c1f4531b89da0fa298cc3350edd4c5e1918ee4a2cb0cac8b2428388960a0a774c2851dd14c561e28de0a6273b8c0d05311862606626eccdd91bce0eb46ff530f838a08e2986c3ab195937661dc83c51bb14c2e24c8418a61304c42544f97889e3e5a983cb1106ea2c5a982ce9b07161b5c2c682b4a60716042c282b0a603160c1c852ffa5fe26e425c8bf6a5ff12fc25889ba847f010c11f51078a2e441a97ec32b023a00f40ce52fb8656460c15982b103823b8a97cc50f08294bde18a90d0a5eb04c41515197866e0a8a8baca7f219a27e27b3c0a100510a0e1418f669f2f0a0c7cb50d98ab24362774c6691dd145be8b3834f1e7e06ca84dc32905653dce19491749bf30bfc3674d9b806203626c9c0af01b1363e37f90cc993737e470983b91965322e2c4838a991316248b742a785b60d4a151c519213606aa10ac333232d082e15382a283ff0a047b941f5991607fc64481f5041a082a0ffcc8b042a07fc1054c89991208046c74c8b9916326c0f882090415326e6d981f31935322e6cd8d9303fa322a11fc329007a010411f4d3b8506041c075424b849e092c69d52f38e7e14e2978c5190a7143f605290fca5df146419992ed8a721c1c0d652eba1d606b2974c4f901d54b9e13692e584e629ea84ec51906664272971c5e3226d3a5e3d68e3d04320d1474b52e18a1a3f7296fc019001a04b2925c66524954b7617f86caa5b708f401f901ea5b33e248338ef508314b5e2728e8903214b5619086ff1c8244d435d80832549398e8218e6322914b4e223912ca5a3398c35d52cf8296079c16a50998a1a4262164c2c906153f2600f82871f914b362868478a59702a4964c11103394b1e0e380250036057c16c52c58b0e19ca055c50f022202aa961c66f201945fe196917ea4d30c9419f9268a24b143419680a922494a4607b9290a58314a478752bf868a49aa95ecfbd20ce3bd40f18fd9247d4aee0e58d2ea57300fc11b40ab8156067a95bc14703154ad618a86baa5670fec60752b18cae1aaa957c0fb2115454e1938f76988317c48a946bd86361af25a7c00f003e04aa598cb4f0bb62cc25a7cc41169d4ab607b8cf8a55717343845257a4ae065a954c2370b8a162c2fa527f8d0e49fa953c3251ff94a962e8823aa54703b423f524d863203dc9268e72a5430cec944831904320d14177926b1d2e1c9c38485cd06a54a7e14482d0a53b18e411d529b866a471a228c4510ca94a6623c847b0cd60e3a94bd2890d894a5671e87ad1d2d4a4e33080fb053d486e0cb8f5b01da486a948c0fb14d54a3e18d9148a51b49547359048a5130c84944528b85be482473952898f621edc943c5cd22bd4a1626c868f0d654a0e62b8b870c063152940c28705a549fe2658f0e85271e7c37e8319032e0a4c7ad527d864a0d6a93dc13702ed318628e8c60a3a30d248e8527986020b4a92ec3471f71486e32b8e428f370cf4344879a8e37486c38045cd8642497212bc2570b991bee0bd86fb0e35321e8568147190e43fa93bc23724eb162c93652738b0a0782938c28924df1994774526d806a0782935ce3d0f5a3f541848e96a4d3086473487b10e123a5a933c68f029e120475991f8a4cb161411d52638c4e1aea8ccc42f2331498691985011d99497e32b86aea4bb1bfc720819724b70a647ad52598cd619948b1525785363d6a92ac3190202065a734c3210dfe39047344e9786763a5a734d1351cd21aea929c6ff032d494691f924f80863e32926c7010e320a72925c66b0ae932461908c912269492627f81b4a423484439351638c2a458a923c1571c7149160068126a4870acc01f82b0a483147c19d81aaa1e30cec878523f8a161074280847e9f7f0cac7df523d89da0faa7dfc1131f7e41b2620c5e3188148ee10f80990f5d403e32b900ea47316142c082b4a46f1804058825ea46b1324223923386fa))) (q (q (ReplayFast.packedGroup 6 0x251e79f88fa920710842b685670abe009c00e80150ae20dac01189470fce32442fa890307f63f062ed8df4992315b42b3855f0ae20dac6488931223a1c143d590ed1cca17447cc88709f2710841b5836d00e20f8a79fc3fb06d63cfc1ff8d549e7f0dac6664e4d88420dac1b683e31f2639343b186ff1c82394474f913521da020c2e8841911f6447479f4f938a260dc41b6933d0fcb145448c47dd8fba24bc25f80710fc91f7625884b900e21f7279fc0710fa53a7e19086ff1c82475489a4e4d88420dac1b683e11c9a245464885bd1cb323d421389249ca31bfc720915d2235393629b842106d60db41f184bf00e21f621fdc3fd07f61162713ce6b21d9117637f8e41223611747ad4e1186d60dc42828e1108f2385632b80ed234538461b5837126cd380e2918e549bdb14f429f8e549bab0dbc1b590b5082e17446e9c08308b346f4876445788ae11648d14dcf86d6356a648c36f06d60dc4285847723e6105c32b85d10106324215fcf910c7a08ea15dc2bf057517262e285c904c137361938fee9b9314942a24dc5863e39426e0c2071ac136d66da8cfb08ae34226dac45b08b235626d5cd73042235126d2c4271815368e272847c99b7108c2148c2e998f14142a14cc5864239648764c9785d23a9a649c40111e91e2e2de91768f1330643018c168dd316647e040058cc61e243c586d30dd20014047457b9386178c4c2442d8b4218821bbc3fb0af60ddc2164c8f845a335a633c2f31dc9309621385db1d010836193819c8403487410682011a3d1e76301876e8efb10dc2f886448c970c7c2ee8e808bcb30942cd85be8b9f1ca439585778dfe390439f84b3825e3d6a1bdc0f9223639f41bc4209865239348db861a83e30e940e6869b0b361a742df837b002a003400984b3008200dc0f8935d03da07f489f863d0c7608847d585cf264a3ada0f8c20906f612cc01b869f008607c20fec1fd0aee380c1d98e148aef0edc1e48dfc83fb32f465b83af196107c66da81fd03e2323a259c37b09660e9401a869d001a08242f282030aed17962cd8e908967166c1d2837b001a1a74259877d1d221e721bdc1cd0b360e9434e837b0c961a6c10485e50d3e1df43ce935d19260f0c0fc8dc08f3b377c1e18e028efb08246588e8d03ee325a325c1cd0d3a166c34d820906f61794325820f0411192e6588e9f192e07dc10445e5874a16fc31184b306d60e441c7845507ea1e741d783b7198e32dc7d790df0c76319c6618cc5045e15e42e085e50efa1e341018c8f038249cc0ef828d0652198c11e864b22e51e7665e83b3086e3852259c4b3197a0eb46f644b387520edc654437b8d3a0dec2598d7b0ebb0ea46ad4577a6a236aa262c0a5083112ce2cd83a5073e35a21bdc1cd0b360e942df820906d60e441c7837b0aee131421b850b039a166c2f8841b0c8a08ec1f781c1096515de1d2837b039a0e3c10480a7098b3f34101879d1b490dee34e820906f607dc1018dc11f2236aa259cf1f24e63e6c310437b874a0ebc0e6838f0b3616fc21b8d7084131a7c6a541cd984a160c2c2869f0d3a12cc0e6820926b60f0c1018c8e839b1a740e684b30b0a13120e6c4b30b0616140e682031b4507360e68cdb0bba176c2598c250d361a7434783a90aee1d749b7837b1c21336e61285830afe37d41d48cdb1c1912ce2598c2499b71a3c3ae4c25839a16ec9ac827917ad1cce3d88e4121d90de6258910a839b4d642db85850b761a7c34d8675039a0ad40768379184a2f7417189cb21121a3c3448a5118461ccc6134c9d8dfe446a612c69d06f21a3c101936e8ea709cc4c8437989661a6c34f85830d3a16ec2db93591b9e2f741bc8c1d23ba3752259c69f0b76160c34e936886f31a742c181cd1f261a6c34f8585239a16ec2db8dcf1b8e12cc1bc868f184512ce1d483c31b923274028807286f3120c14091b505623cfc6e4827307522c9a0e6c69d0d3616dc2c19359039a2e941bc84b308fa03b433a82e3135e04543478689146e2f3c5ea87338a364ccc82644b38d3a1a6c2c1837926c216dc2dd81cd175e1a7c2bf8dcf1b8e0eec1e18dd31b9a336c64e80d11776142c20e43798b6e073434e869f0b7616142c18bcb06f212cc8ee8dce89672f2c5d7868f179e12cc262c2031b550de62db85bb039a2ebc34e869b0d1e4db45e741cd8d3a1a6c34f85bb0b0a16dc2bf858326b237145ee82dd039a30743308dd4839b0b746ea936108aa0b746e793731c4e4acc6ce81cd06f21ccc3a98c250cea4d8c26290a58a2e4bcc8264c2588fa03b461284b90a2a272c08a8a51214a38c2713c2dd1ba530969a98c249b8b1a7434d85b70b064d646e2937126d6389a9bac0d104754dae34f85850b061a742dd93730b364dac34e82970d1e4dba9b9cdc7052e368a713c68f1802389c25b935318094dc634e869f0b76160c16e93699b9e166c9b48dc6a6df160c2c28dab1b464d441e1875d191d371634e869b0b6e4d646e28bfb0cc21a3c600936d8966389a6e2c69d0d361a7c2db858326b216ec6e2859b05ba4dae6e7936987520f0c64e839f1b9137166e28bfb05ba371a66dc401193a37340688cda9b8b19846f68dc509660b743478c009e7f0bfc1808f3f0b560b3a9b3c50508ed4d96076847ca56710848f983bb256508261048ca8a6c7309c3438c22a6c3140427d8476a20b) (ReplayFast.packedGroup 6 0x10747ee85f69caf02948b24e5189da077a708cdb51a01373e2de80729b97184c1304d9789aa373a646c36b06e24b323fdc3230ff524c61a790a8925f143c83c48fb85020d2488648e79b2e07e464648e580e20642470ce57032d1fee14082e505650ff6404856d0abe00541b58023015e17f43fd8ec50bc61ea46fa8ce10e7e0ff429d48b18802356a455c28105ca0cf416748a7868241a244cc5bd0c9106061b68d6903020eac6c148939cfa14ea42bc8fb01f21f4a40bc3391d79077e0ef8da68fbb04c433a84a88ebb0c8c179835883bf205c18a8c9303be0dbc1b583710eba22ac449802f1b961ffc45390810a2a1f743b18e410d76174447088b1184a177444c88570a1e02b420e48e18eba077c71388928ebb1d744988315005e24bc16e835321a20cd43fb919d103d1d7664981df06d60dc4473802f1b96200c3ae88e511c235263b18e41209124c640b892f0abe15c41b58371210219cc1b8836b21020c5416e90d104f224c4713884a92630b7418a8353066a0bbc8ce8d490cc224e2497c8171926077c1b583710e523904675892f11ce22ac8409049126124be675872b0e7e1ca472088171b960dc48e986571dfa1f7428a892f2092229a3eec1df11ca0db41b585370a7210841f187dd1f2d23964728f972215205e17a802f0502205c7088e5104f2389c40c4e51850200541958113222248aa708c2f51b9600bc64981df06e2239c40185172226406c7cb86571c21205e140802f03be159c2af801d002a205c40188ef0656044c6f08f8f055d205e6e58315005e324c1b6836b1c4e01c498f83e3102e205440c84310a2a30944044de18692478a6e5c36d2669370e0988e2e9b7f145c8264dbd8186186a6ddcebb0a65369e80588c49b3f14247014cd98ce61ad2431c8631212178c43b48638bb617744314c938a9210ec6494cd7840e07bc6de4c9383be23723c2c3411f711d7608a92cc8de301d4374c7850de202e215fc36b057e0ea41da8df0857f0db41b58ddf078238220efc1df06da0dac3ae8d6883bf335c2af80150dd2078400e8e51074a01cc2b38d9f05ea16fc0ef8da71b76034486b8437057e324c0fb8d44992733646498dbe9b770e9400a801d1ca201cc374855f03c2159c17a8da7074e372c7c781f71b75369e2af80150ace00741b58dc31f1e07dc6db4d9f86d6354466b83ab1ae5335e1b68d5e8dd30db46af83a50ace157c3748cd721ae367a66bc36b1ae60eac6a846e986d61ba47e68d728dd3335c1d2855f0dd2367e00a801d1ca20e94039836b1b4e0e9c1778d9e9b4f349c10182ef1b95335e7288da70c8a034411d8cd69b3f367c1018dc299af37846d48cd7045e219a6f0c867045a33761158cdc9b4f0dac7e68e51074a159c2af85bf1bc24dd46d34fcd8756081c6cf4da79b4e387470f822d0c5221da6f0cfcd1bc20eac7094fcd87620e9c6f34dd99bb20edc1e683c31bb53e4e29385029dab0ea41da8ca488af149c22b4e519ca23b541db83a906d631da79fc3c1195d3b567288ed506da0dac1e18d4c9dab0db463c4e5186da0dac6a88d5f075a31f2726c33d06ae0c8c82487fe9c4f0db41b585bd09da01c41f34e118a6e1d448e94ded8b7a0f826e7c36d06e24cf26c5c13719e133ae017880e8afb0d2c0da448f8a0e42d21b0c8dd1b9e0db46b48c67075221c46bd402f86c20dac1b68d4d005e37540c08d53076a35441dc8c77074a007400a807306d606141088d4086c300bc1b083ab1baa06046c1436186da35a20c0c36d1ad2373c1d285670abe0d8400e8015075a0ea46b88d7b190a07c43518d8d1b1615f432686e921ae01cc0c08d891b0e033c0b08d1919d6011c24780069bab00bc633c36d06d6356c1d38d68928f0f148fb493b9c4e446a487d32b219924160de81bf05f91f961918c6686ef1c94876402f86ee247c01787e510e337b46b847e78666240a3f2c8dd08bb10ec2a4445786da0dc48734377805e23741bb87e508ae373c1b587630dfe390422e911b226a3d6c87680ed0106195c2e8923f12291f966e787e50ec61bfc7209135080243b23f2c02f11ba0dde29c851306ed115e01784570a72144c3f244579b9e23741b5876308ba115c47d47e586da0dc429d8539095e145428b890121ce243a1bbc36d06e2145428b891906ee24aa22bc4e11ca10dde26a90e6805f23741908457005e0ddc25784d509ce13b4270893b0fce24c4221920501f20fee380874d08c10dde22b84af06ee3a7c1fd437788ae12bc1bb83fb8ec613543f2437788420dac37f91350106390487685d10832115c4a3911d09da1f4a017c8dd08ae0fec210802f10e20ddc48287631c8243b41b586ff226a020c2e88419128f138447d4905895e1f94264891490e3115c21084db128e23ea1bbc931120a142c6ea402f87f6237422b84af08420c840c9856d0ace157c01380150ae20dac22a845d0ec6384426a84ed0fca049c48287e7240a03e438287ab21da17447cc88710bba0ddc01781df19e91f963f285369c23139c22bc42106da0dac1f085bd08ad324619a835292070b8c1a944579c9a10847c9890308ae251e2838dd488af064c01380151c22049c2b6855f06d617d422b8909126a1fb41fd8ed488af064c01380151c22049c190836b128e1c143d5914911f61f4c07c8cfb08ae34024a3d1350106251c88e8f3f0fa5)) (q (ReplayFast.packedGroup 6 0x3e7a41cc2db257d005600a8e511201207e06190ac90331c9c868470ba22a1c2c01348159ee21d8a3eec0c306963a1a2b6c30f0ad91b1e71e87ad1c5e1f74826456d85be0d4a2afc2e91fa9123e1a58fe286c31cb41a290d105b649aa0c0d09d049e3af200ec4291b76410a00ac181002a007448f41df8a461b1a00ecc9309ce0d8200ad081002a23740ef84f71b2e00720efc1df09aa123c6758fdd1bda20620efc1df0a5e14b472a4015902a13dc46e80150ada157c2478ceb1fba17f440c843d102520662b6855f0bfa218a40ac57d04da220a409c5bd0c85123e6758431091d06066338180804f0c4c648401d804e00740af8d19228e20e22fac5f504751e2e19e878a90030b9475247ff8a2e410a3cec3390f391fde05182368fb310f48bd47c7863a48123c5c2e51f511da619d91088d831da4101820703de36ca2b8c5bd0d65159e94a8e9489b71b7c35d43fd87620f2c64f4371814e105a1b7c44301f6414a1b6c3350a3e4b44362436b8c921aa41ae402fa322036200ac015123e00bc1b042bf8a464192017c015123e139c6494015802a00ba011c0c324b900561b6836f002a0afc1b5878b0ace15b43ec862101860d2c3fb86010046231419a8ebc857f0dbc15f836b91ea108c46e42bf8fee00541b686010f1620fc41c402f9ae200561b687d91256005421086012632231200ac01506460db43ec856d0ace3fbc3104015802a00bc6d34015802a00be1b684210fb2180498c892a802b00547eb87c6802b0db431d8015095e0afc1b6863b08421f64300802f087a23ba017c5170ede14e417c87610ec61eb472086c10d7219d49584015805e00543ff8371111900561b7836d08421f6401380150ae20dac0928371117a235c28b908525c2217a1b8c36d0fb2136a1b5c36b10024a9c1fe436b88420dac1b8850d191a11fc26586571ebe42c418d90070d7115c61b684210fb218042af8027002a15c4339812b102a204c46591531031205607d8f8e9007224c73944db8ada159c6e6862086df136c1b6836f06d6200c48c850f102a4be420b8e17040e43d4693481590060db426d842f06da159c2b687d90c4237341b687d90c0220540c088ee902b1dbc19a81811171200e017880306da1f6440f851709b618041b7836b0ede14e417c83350ec6200472086bb0ba247cc40982ed1c99200e1b684db085e00bc0c08802901f32a44388cb089b70dbc1b5842109b64be4675480981623fe22bec0c30af91e2e257878a8fef0db43ec892a89b7136c1b685f10ba21f6449587f70f62390435d831f10cd1fde300906f10711fb6968906e89b70db42e885f11baa203c8a987ed09b61aea3f6c36d1baa203c8a987d90f3e1eb449586010a2e1b1419a88c489b70c5418f885e899f020c06c436da3fe0db43fb448f86de0dac40a436d908a10848ff8d9f091e0db4407448f90ee123a1b6c80909ce20248ff88451102133c2758d9f06da0dac46e842509ba215c8fe8cfb074e33f2267c909099e23ac26e84eb0fda367c1b5893523fa03e47dc44cf9096367c013801d09d2136c26791fd0fda24d40af894101f2362a440d1e123fd21de2b6855f0bea141c701486390c6361a438c3ab198121168ff880903be21c448f483f86763af21fec02f07f920ce6f28dfd0756385a414c31d045e066240fc02f103d206649c8c89107d20262b685671012186240ac50f1df9202664987f783be247a383c071088114d60618f6883bf4784404853503be1f641a486891d961b2c28987068fa74ca471f90d08e0f1c1c4258829005e0c6c3fb8c25102a20ca383cceb0e0e0c5418d888c8e0f42d440a8e590e0e30943e988bc902b0dbc1b580a50a1e107420b85d108423a02404c2e90692077c013801d1d96057c47d47078fda212c4698707128114d61a181df004e00746c94457a6aa49520efc45703bd06061b581811ab5115e29a87d908ae21148058819005e435c40a8809062a3aea40cc02f103121163ec85350ada157c2fa889d09da13942578457122a21dc6de8315110221144198ebb8a2a3092440c5190dbe22026dec36b1172232c45e83751f8122062b6855f0bea0c5435d914904e2218c4408925865a3f3243bc56d0abe17d41b58941126a23ac484851508860dd421190851f02355443b83f90146333248ac34320c114d63ec8ebb113a13b429a89150852237248ac7d9124922762b685671ed236f476745358fb215b42b385350c363aba29ad0b51072203c25785350ec61bfc3b08e3d09ca245492a889d05de23ec83581311c5e2312713c3b9194124661b7836b0c7618dc97c47d992321f6222bc4d908ad2466713890186d6356c46e8c6703011f667ac9065210214ac41c89190fb2451c19984b905451c1e25c870726511f4e19989010fa6457625c81370545451e48c81370fb1372e1a68dcaa2271c2c1a94d8f9b1e1d8a886c43d00e2036a873ce7d2409437e1a78ecaa1032314176835d1189364e765908080471c7400a802324fa364a86bc02f10010d661818358a16b146441c47078e0e14d2840c15f20f30d24176868924f23ff2834c3490a5606cc88182c506b937b61b6836b087a37b2814c66f09ca451a7e6c0a31cb5118e92a902908c505ee031817a9f730dd467d4f97853e1eac17d915e9f1f19846844efd814a105a75dc56d0abe0dbc1b5850f014a) (ReplayFast.packedGroup 6 0x8616d835100420a6a485c1c703820ac470a82ae8043147c19a83130386071c783802105fe19d48f240218386071c0e080208037202c00d835105360bd418981c11ffe435c68e8943109a147448581311ee5242e0e0835105360bd418981c323ea4c8432b8c8280430b54168813105fe06ac157870901da494a00dc3510536202c0e1801b004a071c1748ff905fe0ca4167815f199621e4010808d1ea6242a665c3510536202c0e08d1c80433fe4194801300423d4c0578cca9a3b0cd41898c83201e2382689c52320f534163938e3d0f5a31c2676c5191ee5335637f8e7299933ee466a822f045a332265ece4b05f64a4a641d20b06a531ce1899209240d31c6878923720dd252e65e8d1d02c6344a49ec51906a636c4393872b010638f439f81ad0a7202c421080d691ef184c12e48e7838607141a5886491a31eb4456c5170d89201640287cf1ce62252443c6a1220521f62e8913690d712fc29b4853869e397241dc31f18492046408885110fa09dc44348119022216c1388874902309a413588d084931eb438f82490d891ff612787f9849a33b20f9c33d03e50f7e300864483e7070c0e0883b03e60d743fc8e5d06460c9c80583df0d4a3b5a1efc1c303823b5c00d801300e6214c0e086a90b7a0f7c4358fc1115a11f43fe88108ff33f6c3fc835a90a7004c012818302491fe61938013004a402c09287f91a1507ce41d835b06ba0c9c19188530386070469b81f290a7214c80587f90382239a429c657002600940e0900b024a23dc77b885291ef070443548e7845a34ba435c22d19e907ce0f988e690cb030c12d46eb8dd6364241dc1c103863b5c41d856f0ac2070c009801b03de080c1028c731a6234e417b8dcf0bed20ee0e081c31dae15bc2b080130036347c69581f90bee31c42de900b00e520be0e281c7064a0c2a3f4c44308c507ce69e81f319050a6e46090f50ade158400980250ae6070441d850911361fa4339812b03420cb449785fd105e0a6c43285e30f7e03ec43548658f9e03ec47b429b9a560a6c6c2482f9a0a34243308f8f0bc621aa3f4c83b09ba15bc2b09025204e17dc3f4914110c91fa626e883b0a1240b444d831521ea1fa44a5882f05be2204868893d0e4e1484969481181ee204241dc02521ea004c0928d0b1136202c07b87d4905f1424009802521ea445c26e812b03420cb42689129105e412c412482f8a1215cc01284530ade0084497882f0a4a3f7a417c83b105e21042f1908ca2532084825c5252095445e88b90271241445e812827710c9412e2848ff1004a15cc7f485450a8e114c8254d378d4a08023a2c5070e890806100921d1a6e07cc69450e18dfe390487047878386071c3c350f5a1ea445c17b88c0a22f41dc2b485610386070488b80710b7e1b0288bd0770ad215840e181c103ea16fc21d9058a1eb43d416e889aa1eb0bbc6a550eba29a4902871ce410dfe0c6c870c5cd24ae367286bc333066a213285ec1c3038e0d1c0ad868f05b142d619a8e4ba092392c2b645418a0a13742a047fd81f203ec3fe504b8ade008429e904aa10b053c24050818a3a070c0e391c303554186273845ca08f149c93f504189a2409a7fcc013004a071c0e082b1055e19bc0934fe38386071c34782d0915b177445647f990a61efc07b87f89f9b146428f8c569f8317743f44fb9845e08ac6954f8f912a198447b4f318b3a3cc27c6c9df084e273a7bec519184924d6130893504b5327e76a8c9e8e371c6c88d4f73a1d606aa7b8d0291d364732778c2811de13d9e14082e705653d4e2928da49e9b0d2c06181ae9e3f1a1430b86c89e3704c43008f049e1702ec00a4efd836a47c45d84ee7889e054c2534697803e00646c946918d2e1a442ba4ee38972442a470c31311c2009a769c6ff1c82486a64ec0ed19393ac623d90e308ed3a5671e8e2e9d170cd4744c30f251539662928775002a06ca729c6ff1c82446c72986b889270cd488344638202118a037c137092501a6037806900513956347814f23f1394603c8039002939360da8e4585fe068a71fc56305d20a042b285591255380e15a8ded9f1248fa6eac057073911ce76984730ce536f62de86aa9b771a247584db38f3e1ea471e86e3035a1d7e88d875f2269369e2908f529b4b141c21a85469b3f05040a58876802b00547224d97802a4c4a6c9c01525f5362e00a8f729a4f00548c14d15802a4b5a67dc0151dc533ae00a924a99b700549124241802a0902649c0152451323600a91629913005492c40c5802a0312633c0151ef9307e00a9188981f005478d4bb1802a44a24a0c0151e3d24e600a9116926b005487045e9802a17a2495c0152285247e00a91389233005489f4909802a42f2480c0151d11179e00a85e691eb005474548ef802a4102475c015208d237600a8ee68aeb00542ba4029802a00a246bc52723a1234e0288f4c89b7145c26d48cb8886414a462c037071922f63d486e31ce522e68a48a8a913b294c5d8928d183d22366298b850c0631423c4c78916e5220e27786a708fd220616f87d28087010c7c48f9b1f1921de00a80951ecd1e0600a809d0f0121c668a8c7502c633e2425d2ff1095219e00a858b21c1218e0088f0a90bf336c6d28c0e90af0fd42118da5182d212e5fc8bff096a26f20fdc1fb18fe07e469b41fb842607ec639484585ce)))) (q (q (q (ReplayFast.packedGroup 6 0x24022f3c0130bcd23d600988f491df004c4774575802615d2014c013005123062e891b283e706740cf82ff09ee06ca009c013254e07ca009c8c104e6004a641c43101b9310619590fc983f39046e249278f5a38f428f89270355251e803904892870ca40ff44338a4a10cc2a3492b9c7a1eb49208927a066447a490cceb121507e664281f91a7d242e28688f51c850b2e32385c50c910b1e16582c706151b4606f80470da11b6602380750db123ee143907491ef13b40c84185830a3d12473c66f0d5d234e341828905a522ce006839c83e31abc0f886b49153111c86248a7836206bc27b8e44914700d47a2489b8a2e0cd417191c68ad315a47394895866a145c94b488f8a1647049514889a49e1062442c3330ad922068448fb31c2121e63078eae90eb139475782ef0d12182c3078ceb0d5d217e3848e3d1c821d8495a86350a71216e18987270e5238f437f8e2f02ce065a262c43709891f8617487e090af44448104853861e2202428c85710bd213619188a690930edc76a4847877a251a41ac2ef210920be2638da6904b14a4773469780221a5a400c33d1001208617488fa90370c1c60f480b8b0a49b2402c5eb22c11fe6190921a8fef142c88c47f5868a24aa3f8c31924ad1f861a28c92847f322c11f47cf8656365a3e4c4e5205d1eee295916e8f730bd4961479b85de4a122b7c2ed0f3512ae144865486874afc39342978e4e15b214ac3431d95099675982d4848b12ac7858f68838b112c23c41c3843231020e0d1cd1f1240a2012c2c104c9008688985368037029c8e440138f724a9c01287b9038a0704009930f047638d4186832d11820084041880b00360cc46d880830386070489a86fd0e0a1eac7ad8291052e091200dc01b0add004e01287b9118217440e281c10faa202c00d8295110a116404182370652004a14ac1c503821f5414a456f8026221214ac33110160c4c2e881c3038243b4662879f0f520b6c371856f223600841478295048b1c7c1228d9885370b6c8af4025804a230414d87b8804b1ee401287ba8f7f46a439447bb838a07043ea880b03820c4c3dd87e111ce20d23ddc8e70f920b8c3dd4025804a1ee23c3c34d061500960e281c10faa0094189880a804b07040e287d511ce09e43e487f5109200943df90d7109a4b5442387b10e52145c82683530cea0b6c3c347c9838207143ea82790f92009449047c98f9207043e7881b0fc3434496a87288fab0cb43fb47cf85ba393c45947c9838607043e181f7040636623dcc1f310b609e4136887510a2239c012882110f20d143dc47c39a0a43423dcc1c3038a097412d8601101115ce89090f08ac3092c3fc8ce886a30ba4158402583860714012429b867e20ba0e3c63904bd06e61779266804300844444025869a23da009c80b0042070c0098025038206e40b080f7024a33d40f78cf683730a6c010856110160c4c0e081b9038e435c2b990e10e520d422b9d0d70996111c1898013004a0b6c1778353190604943dd87f10e4e195c72184f72259071e82383490262053c7f187bb05b60ccc67641b98536070c0e381b90d120d2496382ef05a106e6010880b0536435c2b0831303820d4439486ff1c6203b40dc82ef21c50d4618982dd06a50a6e010856110160c4c009802505360d1c85e812523c206e41a886750ae61fc419a92891b7d15ce7458e73128615a637f87631dc50d460e181c705a20b6416d8131004e1fc44a180f709721c6a0dcc7290e561bfc720873f1ce644d43f080830a2a442c29c84af096e10848ea87c924c21f3a010c56108aa006c4058351038222a401087610ec61dac71e87ad0dfe39043968e3123a603b432b8573114614540dc87c3265220941a385691166214c96a832e8ad3070c0e3904d004e19d416d82d0837314543dc81b902c20a6c4128333035a38bc02381390ebd008622a87d50ad2195c8d1802123a51f560e18013004a03b40928e3105de0a6c37e9085104a38f43d688a3066638bc840910b09120d2488f88b28ad30c4c2b481990dfa1c1471e87ab0ae643b4451851522163b8c29c84b70f86223c14d9169104a225471783f7090a1cda2b4c3130ad21bf43828e3d0f5615cc4518ee30faa1f0a2b9d0bd088e132c721868f104a13dc6e184a68ad311541898e31004215a487640218f72070c0dc879f1c7a00840b082ef0536421441288a3066614640d68e2f008e04e46d940218f3e38f43d587c31dc6228c85e88250042059471745698ad21f0c77188a3243642f428588250ae620122b4c2ef0ad21f544514841896e442a3eac515221612dc29c888f23aa45a444a4569a43613dc2858569112a20942b9c3ff25e115a62b48149099a063423e88d3202d15862b085730ce6226c0128013025a070477b429b8386071c17790fe8037202c3ea8351053621043df8ff906520bfc00d81c11d9609cc43c82e31a391f563df87d490830d44174829a8f7f070c00d835105360bd4842456f8652242a010c3130e5a1c14868911b0f7603dc412401b857e0d4414d801b05b600847fc832905c609cc3df4021924e202c00d82db004215ba408c4350e8915be19a83510536070c0e381c112160bfc2b78657056a03b488d86fd0f5a0b4433a86c31ffe146c420456f86a20a6c48583291eb61ea4371913520ee15bc2b081c10bee20447f58fb91041) (ReplayFast.packedGroup 6 0x24c44458519052a20aa445c52706c60da41b38295119222ec2878f8511161cdc34386610e92119407692dd034101a63c784af121a235449b850f015639ec25e8f5f013223b4082806905ee41f4014478f8f1e24544a284b1126d0a9e89882a7221e22ea153ce33061a0454257836906ce236c28c83330e1e1cdc0988727054e062a46dc455221e3fca0f9cefd0a2e07cc48b84b111b63d3c6e78ff30a2e245c6e78f4f1ede421c0418e5d10453dbe48b84b11225208e7478e33210e3dbc4114ff391f220c471990871edf0c0417f809d01223dba7a7c4b90fad236e48b84b9096212dc7a78517122e373c25c80a511b5373e1b483671fe6373a7a7d0fd05fe029447987db0f96150421892491d9923ce49780a50a1e23ca46dc8db210e1ef277fc0ed0cc21192479c0ab020a23ca6e7c33b1e9d236e42184b110791e3e46684b1119107ce3c7851706d20d9c0f98e33235a0c3432b90350d7107ce3c78efd122607cc25e84af116e402c28b836906ce1cdc38a879f0f624124445882711220cd46e791d31b7e408445786570cea0b6c8c248b7822632648368781029a01940c441f383e642ac08881051eb91e3e77e84af0fae130c25f89130a2e22dc3c79063118522de45b83352166418c41548b7916e236c41b48b78a2e0da41b3900f1fea3bfc6e188910ada22da6e1c5291fea111c2868dc31c86068423c819f0cd60bfc1c28473036601ec4844dc38a52111c086811f1e8243044848029072e370a7a0c529088e14340d88e4d1e82242277fc8270ada20aa392c5e30e493bf677f8efd100d0c16196901283e7052485490ab03e60c1417f80bf03424ba43c04efd8a2e3bf2810c51f06d20d9c97b900f8e2a1ca27fcc527088e0d3c4849167036e4b0425684c91f853bfe77f8ff91251124621384909ff3201c48b868722063f0441b48db8a52236a7f1c60f11ad3f0628c8efc9f733c7423b4e5986c60d9c72c92b49f1f05040a587809edf45447ae8241035d229e7ae88a69cbb0d8c1b38e5c9dd70d8c1b3885d1dd622ea479c1a305fe3d740d78e4d028a23cc1204f6da15a3d7678080bb00513c1e78083470a1a06bc0da815109fe1e0469e8ed49e0302fc8534eff900e145477ec36906ce3e02775c5e3080d3b9e2a08f689dab23d479648f389fe34f22a0c0bf0a81236e193834119d522ce1748fa8903b0e8c6b44807923a0d7e7eb835f11851eee1f785748e8b3db488d472586c60d9c3928ec48bef3da47e187ba8a8302ec47a892e89772404014838908f10d7e1af84eb11e615221afc35f0fae12ec83085410bee141c21a90571e7625144768efd109d17de459906111b2243440385231fd2236a2a0c8b320c214942a0890d100e437c7f485f71daa23e22a0c5250a0e10d47758f3b0a8212bc783881c89771d1428384bb1dce23cc3a2850720ae3bfc41b4ee79ea61d16479835f1166418446c88070e8a20c4292854111b73b9c47c474586be22cc3a28806897723cc2578f0120c212ea3a2c51f06d20d9c39b878f0dfa481a1afc7d70a1241841af88f320ae12ee46d84bb122d17de46c84bb11fd0d7e28488b311e6415c7b784dd204e3d741af850911e6150c27e902520c20d940528745219217dc2b1839b1abd3dbe28488f320ae22cc7b78f8f06bf23fc1af88309f1f14244799061014a24bc8478da49edf151c479c8b3086a23ca7a7c70f1e17122488f4f079daa24da77fc35f122d38d61cd839d0ab200341c7478f862a0d9c1b487210f521ae419a87150e121cac2a9854d221215b471a878f0cc53bf625d835e9dbb0b6c7a74ec98e5a009a252c6611db90ae677f84a50d160ae2459c8b31dfa409c49148b389ba13441fa906106c60d946b488b31ab512461b183671d910d7e28e849106be4ca277ed06106c60d9c2ed831522921e9c39e8efd080522ce459838c9dfb109446d4ee789823b52764c3150bb63b2276ac36306d20fee07c83fb240d3b2e14091d69d931c948a44dd385020b9c8384d9786fa365c32b914b26c217446e98ecc9cbb3b142f18e598f4e1cf42034e518cae1aec2e8914a8867141c21945478a4a14242a3470f86d20d9c27a870f035539162e88e789c7f01c40c44e358aa6153c3d8867d223d3846038818c9be3176c8764dcf86d20d9c39090830f6a18a4362449186d20d9409b84909b8714a480b4cd786463b82375ccd70dd536ce10c8301050e08e472d803b0051369e6d38df1075a38226d3c3c50772377a2b9ce3d0f5a15ca6cfc36706d21c526ccc3211d01365e28591a31eb603b43d491e71d9136462de842f07d5361625f904920a61ea4278873f10d534f63c08f6f010134e608287809a6f1494698cc93036510362068c8a9127447425f88929a3f087c0404d1d8502426a68ac03f24e52486061825e8b8f161c2e385748027004c490490b8026242a43ac01310e9091600982449a0b004c7284069802601a267dc0131b3d1a46009869099ef004c72c4ced802638fa675c0131df91e06009878090ef004c43b4015802600523e7c0130f9d33a60098d1499b7004c67d4ccb802633aa649c01319b5090600982408fc3004c3f04c8d80263232644c0131911031600980c4981f004c6074bb180262ec24a0c013128124e600989388bd3004c2f447f580261fd248fc013123d246600989189213004c48449018026)) (q (ReplayFast.packedGroup 6 0xc403836906ce145c7c084af0e421ea42d7870521761d8c38886f7269a07c434988de8e2317440ad88070a2e000c1b4836721761d8c29c84210e421ea42d787050f62189c362906f05f206647ad8083025e40f43b6883c8def000c1b38369100e145c39087a90b5e1c1485d876312661a4e19084b28cf718fc0ad82f7100e145c001836906ce42ec3b185391f0212bc2d787050f620ffc0cc82f923621b0a327c1bb0c7e056c17b88070a2e0da41b38f81095e23e425e88e511b106ee31f815b05ee201c28b800306d20d9c85d87630a7210847c084af0e421ea42d787050376065c0cc80ed01063d6c35d91d50cae1744992864f1d524adc418464f80060d9c1b488070a2e06ec31f815b05ee16bc382819701da42ec7c084af0e1243aa0ddc3210005056e3eb880700060da41b385171f02130c25f85af0e0a39cc85d87631dc618fc257864f067619ec349883d0376227c0ad86cb8d1e1e2a349c003100e16bc38282f90332020c0cb80ed0c7e145c1b4836721761d8c29c84211f0212bc39087a924c217dc8ea88968cf7237c47188a91059193e403800306d20d9c28b8f81098642ec3b185390e421ea43d886c50c9e19ec36588e88cf7193c33d836906ce201c00190bb0f62145c3628f81097e16bc3828e730ec63b8c29c87210f521a4c365c62721d91a4e49f88af120e24cc340c66f244d193e1b48367100e000c85d87b10a2e1b0c33a87210f52193a33dc36906ce201c00190bb0f62145c36186750e421ea433d864fa09e193a33dc8070a2e0da41b390bb0ec644ac491464f900e000c1b483670a2e3e0426185af0e0a39cc31f84af0d5e1aac17985bd112118fe46188070a2e000c1b4836721761d8c29c87210f5216bc38287290aaa154c000854f0a9a1544189833506a638c49888f5b0d7647540978005853220a400245f78cde1fea2d7c80706d20d9c28b84f48a633a0c1d180571c71124635685b7095615d2232cccb0d5a16dc9388574880f139417a9029239a19bc2c886af241a25047b8860b100a3e22202c68b0d0215d21e8c43701b10f3e001836906ce1d121bfc38902490d8e07686571ecd0d7e7ae81b4854f0d2434986ce852f0cb405181a4848b14a448481b6840f1efc2b6400386be000c48e41f386fa3642001c003101906ee0dd84bf040d06ee3ed84b9125900261be843126c2105a001cefd03e600240dd8003048a12fc25c8937052a24b2122c7f30fb60a54103c4b10fc5000e0dd85530a9e081c3f987c50fb612c43f1868721be1ef428c8d8d0cf61bdc0014207897e12e449b88c9125a1a1c10391031079081e1b483670a320ccc39b870f0e4e05b497b41bba0c612bc1b181bb040e1fcc3e2852b069e091467587e3065a12dc3e087cb052e09dc3f54207895e0d8c26184b9040e14ac1a78ceb065a091446688e310de09dc49f8297981e0e0c6ad42458a56370c34384470bee128a103c8ed1b8625120ddcff506d20d9c0dd884f0fe6235445a851906661cdc14b41bb9fea06ec1b48367048a146439b8d9f0e4e1c2410387c50fc638bc24486891b1909163de84b91085081e25c88cd110a22920ddd0470262230c41b83330a321c3a089c3151f2e474a034c34f048900260348efd03e600247fa8912801300241fa83630226195c0dd89371ab611d41e741bb87ea0d8c1b38e8f2262421c04181bb040e1e9c39e84070bc6208a103d1d320ba21720ddc36906ce146439c87210e7a1ea48e98eea822700241fa84af06d20d9c0898e8f2262045484391ad08fa020c0f181bb119a3bac28a87370e7506ee72c85e31dee2152089c3f506c60d9449b889f1ab635a47d98ef702223e9c6dd40699dfa07cc00483f508aa12f4034878f0376044c10388d511da22d4897934d0636213c7be894c822711540898db51f660bd415a41bb9dfa07cc22a80690f1e12bc0dd820711aa0bdc87b4207922a230a0ddc65706c60da41b380ed022611943a4874d0e6e1e9428c9049104e24c445a40699dfa12c425e81f300120fd42578363092201a40dd80ed0226081c4528891115e1a1c2de8d5b08ea1aaa103c36306d2198482487a108c906ee77e81f300d200242488315097a11541fa836303761e7c3d3873d06fe0f3c6ac82a71f66081c69643cf87a216341e783930c9e00f40ce819f05fe13dc36543d186c6356a1e7c58d07264bf433942a786c60d946b38d59054e36021bfc4bd06c60da41b283670cae198422d8db519fa1cdc298840519fe020c1e7906d112106ee22a83f50002153c2a683651d8a1ae4824865708b636d467e8fb319ea06ec38887790b5e340c153c3d11d6d01a618a845500120fd425780690d72412432b845b116a044c17a888080d30d8c1b4879f0f4a1d34034887b065a028c836819d1dfe22d2034c00906d20d9c39285310e6d0026153806900122434381827310f500261538069095e0da41b3800911f21c0c4368797125a145425b88df206a0c541b192b50d7237142e88657126610bc2de8d5b0c7e1aac1bf860b12811e5e18a84af06d20d9c498883d0a321c5439b87290f3e1a1c97b86b905b6497a004c2a700d212c400488ff0e0609cc4374009854e01a425885530a9e24c43438d8d0cf61e5c79c80090a3220da004c16106d20d9c00188311f0a209c81a9048800700240018333027a1c3a034c78f00d2) (ReplayFast.packedGroup 6 0xb6c3ed4dd792fe43344a94dcf9d3608ea44cc43d1131242648481b29b8723bc06c4db58a1a14a47a0809d1c9936ce5f68b9d097e251a6d6c32b023a06726d3c60317e522960da8307114a3932460c8c12535367e4a4866d0ae936462c1847e9b1f0c6c77d4d85862a008233dc2190cf536062648f0e8fb739043ed4d67851215d241fc32118491f6e80e87da902f180c40b42398c0620fa109ce9b1e4208e2102c213040a36b2650d17f015a328233dc1e706160a240f4867a8417082c11b4d598afe4992486d1eb1d660fa230dcf170c3510b611e8643043a10b223cc037006611e230dc90d0c351a560268051202d113622686949873356461c48fb82aa23ea34ac695095535665de88b513ad34de4b184bf14d905a60b48c689a5b0c6c51b417582ea31a463a817318f9346e27b84ff0839340e2ac8f7899ff157467ec5650b7d12ce3848e3d0dfe39043b084b299eb050c0c64cd98c8e0b2c31047fd8ffa1dba3cac79519b133ae4ce84bd132d331e6888cb302c6346a365c1310d95328611b900517c708f42c58236951f1e7456f448183ce057424040978052025c04048db95422a3c54f88db1529115e25e8456958f1e6c2de883493c70f341e08ca0915f22bc6c14577864215da4a6ca4717f644744df4945884e1e722bbc7b10aee1ed249fc86b1cfa447249bc6470c8a16c42f442b385021a3c1a282e910c23ea415992431da124ce14082e9202908fe1c5858d047d22a633888a89263111c251805b1e1d24b619a8331171524a65c182711895248e9138e15246922be1d58d68894f129c251814d1e911a2e265868b115d0ae60a48529057124763b1876b0e5a20c248bc31506a524565518ab9116a25b2489cac7097e25ba312ce170c4a3862486c21d04791e1e10c878683eb3a6c2c181f4920f08f411d803f11b923fe28c92ec80ff01fc1f948f984b2236241ace551d1a20d2476c2e91d9523a619a8517062a49047b9870905b6390492f91d291cb0cb418591b70432188246fc8df2131238e27c8f9c91bf40ac8d648db8a2e1dd246cc28105b123562f985eb0ae9233619a856c91930fc447a48c3a12a211c7138dd69177237404045bb83ae08ea2dac5b50b7615d245ac0fb1b09203e6d3880e915f111c665840511530e1c38948a589f6020244fce8d1f8639c244bc44d0ca921860a78844815305344304097812e02a2448c7ad223e38f471791d3256a19342bc800691172f8c8248b9a91030b7c25f802090ff1d8c720904917d921ee26b91c490df111c28587c88dc3108c370486d8c263ae2430c143005121761cb83e290ab1ffc4ef42bb85763aac48f825c909f0064006812a908727bc25f8c5c844727b425f8c5a81cb007c07282228deb079c3d146c992821b22054c0a90051112e189830f146504f609e86f500150ffe22583fe907b087c9188d92906f0ba47cf4831862a1734868482d8ec61dac2e68ec890570c640cc45e58d5e07c42f286b4904f17448e0482389be331a40ec33315b520361c08418900f0cb496547f38842106a36ec6dd0aad1fae29c87511d891f8e2718d968fb71bfc71d47d78a322b6a3e8c38100891dfe304877f0e8d1e362bc86638cc61e343aa40eb81d600a23abc64d0da319f43ab87548003000436846d980021b623afc0010ebd002e000800a800f0004003474780021d1a2abc0010aad1f2e0008f188eab00043aa46d380021b4a36ec0010db91b5600086d48f8b086c64947c186660cc454d42bd867e0c9410c82bd1cc11af633086bc8f7f03e478a47bd82d634623d0c3e10b4e3d2a3cbcfb50dae1dca0d0c32b03411e3e1be84e11b211e2e4e484bd13c50316850832b05020ba481f92310d2e336c062923a8ef30cc47444775863630923a4c4e11b2d1d1672886b88e77365c5ed454d85ca153239cc5f11d8d1c962de8c0c8e230a04643470f8602321a37bc4eb20591a4e32b91d2834314247e881a100721a461a38d3700f21dd233dc5e91b65193e26d88c11d7918fe2578d968b5f36642aac6292631154e05985518dfe39040008321223606648a480df005a3e922a7c2e1039636722a6c323050240541b245318dfa1e7c27ac82921d90ffe086923286d3363c895436785fe3f521b2c7090f62447c920867502621e2a17bc7812591056e2d38530800b1a447fc400182b6000449440038dfa1d843cf913523aa14e2000c0011e22000c8814001800220da001c365103900064038fc1100e1464001836906ce000419084f50e42367c38287a90ec63d6c09789128003201c28c800306d20d9c39087a9000a413c00041bb9c5e04c48234005900e14640dd400180060c84000800306ce0da440385190e421ea480e40018006201c28c836706d213d43828199010612bc23e93251b3e1d8c29c84210e421ea422a8ea921da000c403851906ce0da427a87050332020c6cf87630a720ffc00088bb000a0cdc43f8e790ff6078c43082311a5d001600188070a320d9c1b484f50e0a065c257870f0262059c3e882f703150006001836706d2201c28c87210f523d6c6cf87630a7213d4382819907fe065c39685550aa600042a7854d0aa20ccc0028352879f138c708415b900e145c0ad81bb81da0f3a0adc00306ce0da440385170e421ea487688070a2e000c1b483670e421ea4827867b0c9e06ec31f815b05ee))) (q (q (ReplayFast.packedGroup 6 0x4b6c106457188462712186ce731605099e347857084cb0bb47fe868f0d5e0c348d0413584ca04d413389991ede3de48598a949ef30cf43fe8fdb0e3a1bf45abcb571ce6288a70acf790d75099e1338e149ef3174444c4f6f852a2e0270ac13504ca4a9c595457185da15c2132cf79044a09942fd8e3a84cb3de409a8f8504ca2e2c7f38e1484cb3e147bc82650846108435f82251ede2dca7c2cf85026a3de411282650846108414a8f6f18313e1628b8f7904ca108c19c8ec50f3e1eb4362860121661f642b98ac49ef33de41328427026a3df69538b3c9ef304d414a8265084610849538b211edf16f444c90d919b13d3e7628a8c951f243c4ad426584ca2a3c8598a96951f04d47b79153026a0a541328f4f151e2b827b7c135052a09947a790b31ede14e47b9c51715c13dbe3b18e41151e32f27afcec515f909961328f4f026a14647af4f6796be39cc5154f5f97121dd41abcfdb16b1099628c85390ec238f41ab8135066e06ac09884d50d1e0bb41328f2e9e9f0d5c21e8d7086af04d41ab82951e9e1d8c29c851717153d3e7a78e411d8a3d7a549c96909862a4a7afd0b3254e29ea7a7c2950a3214e43b18e411e9e3b149538afc9e9f146429c87610ffb0cf41768ffd06023f521abc1350ffa0d5a7a0c97d09862b323fec2950ffa42cc4b98f3989862b123fec4af0ffa2784769c4c31831392e45a8ad891cb23944be4357826a1a3c85983569a5b2ac49478aec99db3b1459e4929864234b21abc2ed067a14ec3b18e41254e3f6c38e835706020b4c09891971d8a24a23fec5170672441429c88ff0cea1d840588e3d0ffa4904675ce8d2611335e2f7917096eb0c845ba4cbd940e37c457641d98ce2048c0ec4ca19eb61ae45bac31b13ed24a653e89f31006259a489c913098625ca478cceb098612fc5ba48e5940e200c55847cb8f3a205419e82e50f95230654690cd140d226e54590cd140920565e2880314c91f2e29d876118b2299456f88031faa0a045e2474382ca205236ec32d1941025e46e80968013142c00442f780220bda155c2df19790a9615582a48d8f0cf466b436f896a0dba2c6c34519d9082e7308219067e0c9410544738b1a11ca327c3211da5173e1998f72885b145c363442b8642173a1d2c333054506ee198833506662a8209ac1bb026a09b45bd41bb826a1b7421181bb04da2dca0ddc1bb21660e9409a86dd16f6273c4788acf062a13541388c2f085616f47ac8743186224a489184bf256a474c61485790d1e325c5d9865b1136181c30287ca83771354460813521661b74210864f037616f47ac8e4b1252249c79c8121085a09f40b6868f11d109f618a83330a32108413e442d862a0ccc28c8b8b178e09a416f8207167e3dcc2e880a3065a04c42168643047a12a41848307072a239279cc4d50b7a24a418a8519144a299c89192b50ba21a3c32188e90c0205b494d4e4b8a320c5449484bf189a2e0c89192b523a6174432b868f0c861ac430082db253524a618a83330a3214dc010876305b6390434786938d261ac20ddc33309aa109c5c481bb18b2448c0c091d3097e195c494868f088e23a435581311e5e238c7dc41bb862a0ccc28c8427037629947259047024204c45e282df1ee5392e1998c4b097e392c1518e5d178906ee28c84271d3e24fc38481bb1895193e26a842708422a5c56f8331062a16f47ac8ae10a2e193c25f8ad91d9627fc090867d15513b2e210842715be193c25f8ad9062a3a7c74587b10e522aa46df83530cea0b6c7534927862a3a7c42d90d10e1205b471748c1826a42cc36e84211f1a266c4b982690a320c544c484d50b7a3d644f09123256a474c2e886570c861804837929b0f620b6c74f86b112b6028c196842c8f2339f443546d58626008233ec2df1182081a327c3150c9d09f64609136826b1b7409a81cf97c2108c5eb41358dba26dc8598be11e72395455b8b67066e22fc26a84831eb22fd44938bed088e04845ce831b1d963d043cf87a51c7a1eb438c81ab21e241bc88f8135026605b40b380b304a21814303871f04fa19f43c887cb0daa197c0e782a09e832e7418d850d1d8a1aec35c8b150ba2195c051823b249e11da765c3370a6e486475e87630c0a181c7208eca924f2d9c19b84bf116a21ac1518b9d0ec204c41748f2f1d66249a79ccef709aa16f45f08e551dee10842418ab716ce28fc19b83211eb22fd432784bf17da3a7c3d8870920de447c0d586050c0e19d40b3911b192e39ac7654f2181ee3c5277fd0cd16293bf62138bf29def2fcc2138be09d93433458f46dda166120c7ac8ec91dee3bf436e8efe8eaf17542ef87569e33176c95a4eff95420cd428b83150a721dac39689029dfb268c4b483350a2e4c6497785390ec21d8c71e8e410356011c44846dd8a3214e43b5872d1d8d021e7ad864d226a43b404580870baa177c36e4ef796ce3b261368ec89dd70c4c718816521a13b2e45f8be1173a0c6c35d86b90bbe196c3684ec99d9642cc7ac90970a721d842b98ec89d973d645fa4ec9a1662ada47dc8fb0f013b1e17192f69cf709c45e24e5d82622082379c6f3001504761a486990a4e474414081ff023a042c10488dd0b4a057446c4e5993f239cc5514e558a322ada728cb1f1492243c5f54e3b8bc6361a713d0cd1ce62bfa70bc3290fb538564878a249c23) (ReplayFast.packedGroup 6 0x22467398b9a9027174440943618ec20d843b548858b7a325a3a8c7511b891b1e4fe8e73154d0c361868a1084a71b1c12988aa841b145c5fa420b841614a42be81348417082c1068972823f047c6d9888484173b84105471d8b6e206a105c20b11221464106871d138227c489587631c823c6238ec891041a3e34106820b0e392246105820d11222782547c5b10c8d2246106889113123b14547879e912304d41068ecb11212a3e09a833b257e0b6c4db92e31311224628c8a8f12b63fcc4c4471d89060cec47f85190a721d8471e9241008e1d8c720876f112226da105c20d13c204d419f871d04162a3c28c89510ffa000a105c20b24d2256a770c26302693a562ed8b3c8fab3b1458a43db868a3b82132c2190fa9083613283db026a083474a90171eb23fe280bc86d20062b8428b833510d62a0c56c85e30242081c554420d8ec6390474a8f191d2a1dac39687631c8209941ed81351d8a405c5458e4f200a083280bc86d2006403c7a75003865a08640518e4f0faa2f8c801819c9d2b099474a50139d8a29fc1968219124a393c3ea912712293b0e08f8db3821a09f605e80c10051099613e851907b604d413283331b6621ac8958ec318962cf409085e3040e2f12761ce4f200a312a6d9c265066609f428c83db026a1d843b58e3d0e5a38bc0d6856d026202c4460868f106e1f9e13982791619099613e851907b6099409a90131d861d8c72085191dee1f9c7278db29d8714640908ec2a00b0cb410c80a3224a1f547e0d01f1cb53b0e5f987751739249e72087e797e6371458a427d87b6099409a8927066621b428c868f0fce14dc4358539095e09f4626886d02422f1c10385d10bc6249459f427d9d863b2c13e879f1d8a2cda13ece3d0f5a10b495f8c7100ba0b6c0f48e910b7a09f2765c345065a230438680bd0cf53b0e1998121034a226c393879f0ada3b1458247e7866614643b0876b1c7a1cb471781ad0ada04c4058883711823bec3f349278a32249c4358ec310da2fd2761cec317da069458a8ec98f3e3b12761c89b17d9249e3b18e410ec221b44938e4f05d24afc65ecec5163d249e3b18e4110da249c5d38ec506362c7c35d85d11249249e3b081a5173a23ee45a8bec91830d141968219014624947558be31269226e1968219124a393c89387d489373b0c24d4885868a097c85b81e711e906961a2850d1c7a1eb494a8c710606087c0f388f511f606921edc265026a0f6c44288c1124e40143b186ff1c823c6444d4927a2ea39f465e48c1826a09941ed888510da3dcc4ff813504ca0f6c44289271d9621b43b1876b0dfe390439688c11d923bae76289f29d930b8c013492794fe243c4fc48858a3222147648927225614dc42d8a64924f0ccc3b087630ed638f437f872d1c5e15b40988eeb1f821a3c4938f9e9d9314647649013a2562fca764c345147e1d8c37f87611d92433414082e91faa3d6458f48858a32221429b886b095e130c459833310b61a3c5098a5f149616f464b85e3040e28c2459cb15121e28fa442c86d0ec21d8c3b58e3d0dfe1cb44598e2f02623bac199856d0d1e249c95f8f9f1109249e16d82e921a20c4450548b38ec21d8c37f886d1a5a4afc1748ec9147d0f6e09a892711660f6c802c2631ff33dcc8958ade997b2afc72a912a87b704d41318ff91166249c09a876b0e5a1d8c7208cbd07b6233472789f69ff322cc74ac265156d22ce4938265026a098c4594a539be22fca459c519043222cc8958537068a2fcc529885b8626401442d90d10dfa05b474a4a5394a629e2459c68f11653b2e4368eca924f04d4132886d124e3fe455b8f7313fe3b2e29b8539095e130c5708ac5066a16f47654ff990da1d8c3b5872d1ff20f6c503900f866a328618a890287b7390437f92071ce638c40768e4f15623284555802725aa3a7c32b84cb08fa05cc9a48d6b07b63a6a7fcc6ff13f246ec72c4fa585fe39a2493c51904320d1434788b30a6e14e47fc8927095e299c7d288e9862a1c9c474816d21a14016718831310b605cc8684ff98a322fd451f8ff39d2e000a459c3450ec21d8c3b58e3d1d2e1bfc3968fc3066638bc2b681311dd622cc51c4fc38dfe29247398e6906522e9a7e0c3330ada282c13b8a369d931dac39687630dfe1d8471e8e271dd638ba696cec9149122161338a49110a28e2132c135067e1c74132420d955e22d4572420b84320834051820a917b39cc8668a7c84cb099409a8295117a34b45038a050a2e30943f28b749a5b0a5428c8d2d1f820bb495f8a79107628727e0c7610f3e44ac7628a1a9a5b146414a833f04321f945298a790eea28e2529c519252a1d848958a64917b294c14a87e51f82145c69688bd15613f065298321184a2b7a529c321121e0a5419f8519184a294c5a980031f734a5418482ed1fa9000e190800294a70c8428c8c25052a49a462c42679ce643345874265826a3ee480c89ff052a14647e0853709860cfc257829505da3ff4132826706021e7c7ea8a529f831d843b18e411d8a1ff450e4fb9921e4a9c541890f0fca0a5428c8fb90a6e12bc261826716413ee63b087630dfe39cc3fe8b0e9f4f109c56f4fa593fe4a5453340af81b2036c01880ae9f3b23bc5f14f97897a251a7c2c4c314a53de638e83071fb608327b7c6ff1ce62f1a193c1311e29083619380a30faa)) (q (ReplayFast.packedGroup 6 0x2ed45178df10f952d5680c8a538366294c3448ef91fb9294e0d98a53254e478428a84b90a6e1d8c37f8e5916aa082c7398a1e94a704d45294b559546082c5aa4bb59ce64a3c5234a53a54e2fba48bca611ce62f02473c21f07b511162e892b484cf06ec2b641b384ce11140d9813511ce245c5298c530a2a12e429b87610ec638f472093291e9e1f3e061857d1e023d3427b84ff02a234f43e74a5391ce314c28a84b90a6e1d8c720826d1ebd245e09a81b3088a099c4738c530a2a12e429b87610ec61dac71e8e410e5a4ca448b8db31e9d245e5c5833104d215b458748e798a6145425c85370ec238f499488e71466393c48b4a3381460cb48f7819d1e02042c46e914e922f09b455048e7a006314c28a84b90a6e1dac3968bc70ada0cc497082ab1721099e09a81b3088a239c133890384e62872133c445036604d44738c5303660c4c28a84b90a6e1d8c37f81991c6203b422282671c82474c35d865708020b8c17482b51f12371a473c8e718a6145425c85370ec238f4994826d0502240c50391d91459240e28a84b90a6e14ec3b148e798a6299c28a84b90a6e3dbc3b1444583661d5c22248a18ed61cb4650475584fe1d52222c445036604d417188a10e5239042ab48e5a2563142442c26d04f22a7a222c4450366221409a875711c91f163e2846c91cb403c28b87270e561eb439f8dbf222a44ac33a84af04460ba44734885888a06cc09a87570a2e09b417188a10e4e1ca439587ad0e7e36fc88a886b0cea12bc26188850146400c8b28b8c910b0ba470b8a4f110a29a2450c335122d204e1718020888b06cc09a84450eaf12e42efc3350a2e112e1718d84888b0cd4222844b0bbe109c5e78207216a178c62d92e11695177e5e0844b0a2e0b7c187929b0c020cd421082070bab1744322444b8a2e429429c93190b261d8c3b58e410e5a233445083150d761d5c35c4445888a112c2138a731d162f3a225c44b088a108c21085170baa112c222833514663a7c39489028bab0cd416f8e892536293c3008813040d11162258517214a14e498c87630ed6164c37f8e410e5a233451988a11c6248140cc90ed1eb603bc1fc85d50bbe193422247d58ec639043ea48db826e05e215ec5150ee906ce15e81b320c62fd2455c4b924f506ce46d8517057a06cc09a88ab1dee2fcc5f784b90a661d843b187ad1c821ffc5b380c311821f52455c8e51156109c28b8abb22561e743b08b6b1d2e09d458c48e5957e216c60048dba0c60af245ccec516951f2e5d291bb16390af615e81b30f96145425c85370ec639045298a3e8f9714543e588b91fb61dd451848b98a2a12e429b88e50ec51f2e5328515097214dc3b186ff219a3df215ec13518a606cc09a8517057a3004521842706d214e43ce8b190ec62dac37f8e731c9e2e8215ec7cb036604d428b8c51084e1e74530912b0ec61bfc1b48e7311723d347ed82bd161122e67ed8b5a8f9706cc09a932f0f9622e425c853711b61d8c5248c0911cb39046f848dba65e12e446d8aed084e3f6c47248db897214dc3b18e410dfe457417c914914f239cc7ed8bd491734cbc6318c0314ea44ac3b186ff1ce63f6c5e847cb826a06cc5da8cbd026a4cbc25c885b1f4e1f2c25c885b0a661d8c72088db1fb60bb43f58b751cc222e246dcfdb11b532f609a932f14c220fc628458f868e06d469681ae8aaf3b1459c41b3826a155c0d98dcd2162163c25c85370ec6390465e8db3818615f47a68d2d89ee3c0478381510f0239240698033033d32f66e69003197a373442d90128b1f37345f741b38aae04d483190b10b1e2fbc25c85370ec639043ea84b90a5e0cb405192e11fba067427b8347036a06cc05d80150066037421e84ef1af5163e2c78bb597de22ae42d8ab68cc7019c06b4557826a198c4558fd70aae2fbc77187630dfe3bfa2abc55701860d2c10c8e8717de3b8c3b186ff1ce62ed45ce45578aae311477187610ec638f437f91750ed234b2622c90f1631155e6228ee30ec21d8c2ab8e971f8531168588c031fe62aea5dad13b065223a68bc891e8cc7198c455cfd7147d216e19d915c8cc704d47eb866318063b8c1908e510ec61bfc7208e7322361ae45d380ed0cae0ba468e46639fae216c77184b90ec61bfc7208e73219a22ac190885915de0dec26d86b9243217542ef86770cf2198a455cfd70a762e7242dcfd717dd163e5608b710416300a2abc6ff219a155c53f853b1cb1155e9538fdb11790b4635982d305a216c48c6453b85d2385a188cb7104162b02131c51518a5082e19b915c826b082c4e7813504c6216c09a85571156082c2c7831086c310a429d431186222cd413b8c44862312041888023159e145c2408361119a1c9c395873f10d62ed22c7c135041622ac2ab80230b1e1204474458f866a0ccc56b44818d1e0d1419582e90b1a0a044a4883709023c4c2ba81550fc2163c91680290562087c15248e98416216c4558315026a155c4748273166923a6011851706c20b7c466929b0e4e1cac300873f10d623a45dac1a5185123a610385370a72174426184210c8616f456143618a2e1a3c0118aa706c2445443584af176a0694474485b826a400c2ab431186220c3c5814557826a008c42d44458aae111485d485b9156082c52a8acf0e870c4c28c833310b614dc0108743054522ae7eb820b17c1) (q (ReplayFast.packedGroup 6 0x1b4e28b8179026a295c5698c3d064224fc3a18c3317ca11b4739911b176e17de07685f688db145c37e86ff0e0a1eb43b187ab20de498c29c42a58e4a05e409a87cb08da30fc77187610ec638f4720932923a62b5c32b83470da60cac1748281036640fc92182b1166a0a94134883d17011b4e0bc872503aa30e2236c7cb0e4a05e409a86d30e821d5c40943f9850211b40ab83f8902728cc1398b2e8e831b4c19a851702f204d43a084b908951d0619a851715a60ba47fa8c33097e14dc0c08761257e2df2369c3350da6228477146d3826a05e431186d3176e0aac0ea8c328da71b4c42d8ee3154e1dac39688cc8da70cd428b88fd176e2b4c18a82df119a081c010929b0b9e1c9c39585c10986059c3d6873f022636fc29c865f0cb6164c36987408f971c940bc906317c11c963e58179026a0c543928a5714ba145425c833510251c9618a87251dc61d8c37f8e41262239cc4528bbd256a14ec1178b34914b12e4385c2e30e151e362e0878c8e4b30fc7458bb70a2e24fc619866f0e862b4c0d98b2f0a621eb46df8675102a12bc2618725192d205688a84db0ec61bfc41447cb8f9605e440a884d17c11c8e19c92190e4619dc33c8754902b205477187630dfe05e47eb8891912228f240ac7cb02f204d461f8be5026a05e452b8517102a39cc4268bb6902b1bfc38287630f5614dc2618c0d203a226238dc0f705c21c6a3e5c7cb02f23b8c3fe87610ec638f437f8e73102a229455a83231265229677187611c7a1da41058beb0fca2e0240ac6c70ed22ef23feca5d10b627f23e5c13502f230fc52b8be5026a05e456987cb1fb62eda3e5ce730ffa1bf23e2ceaf1bc2463c410475b8a5e122a38acccb09c236f22abcccb09c21aaa245c28106921a247578edf05d243ec305860f08ca13bc16843599b961d6c1ac43f98656490c34b8d930f023d740d184f7114907567808f0701762ec476a88f5060202743c08c930e9d074e33092ae83670ca41a382e9050240fc92182b1236e46d415289190f8905e609a81b302f2074c0ea848b07f23b8c3b18e411e3233b2245c135036605e40e981d509163b8c3b087631c7a39049948f1915bd122e0ea87150ec6390478c88b883ab47840ea87290e56390439f8ee30aad07560ea8ee30ec21d8c71e8e4126523b1454141d5a0b60c543eb87c106a60b6c0ea41d3836647840e943f98a5615f43e541d383a605e409a83f909151c563eb88e48917028c196848b0a2a12e429b87610ec638f4720932904da1c5478c8a9e8917028c19687d711ca1d8c72086b709161c562228e5a89173c645c943f982f206cc09a83f90e521cac720873f1dc61f5c29b92b50986174444c8c1287f3416c13683f90a2a12e429b87611c7a4ca454b43f99d8e2a6a0eac68920ca3abc27e860b0c1e1194248865723a61ea439f81d4855f09e41398a8a83d72a7c13b8a7a83a7074c0bc81b3026a07ac1578515097214dc3b087631c7a390499491e11dd507ae0e98179036604d48f082af1dc61d8c37f9311219a390428a8743117a4ad478c868910420fe45458d8d0e2a3b7c2458fcf1ad1074e0bc81b3026a07ac4588515097214dc3b08e3d26521d8c7208315184a474c32b88f9102a0ca40e98e691409205628a8315184a299428a84b90a6e1d8c18a8c251d3e205247cc515097214dc3b18e4123a6195c47c891703a7250c17481d3230d245e28a84b90a6e1d8c18a8c250ed61cb437f8f67066215b473d48f98a2a12e429b87611c7a4ca444248b1826a06cc0bc81eb0366478445848d9866215b2458c51502f212e429b87630366416c3b08e3d2652390495a85d1113222c413689f49163390495a86ff25aa4c4474d88b08fab0cc401041eb83d61f2c7278c51122e39ac78c47cb970a1ade1388c5083d7416c8f081ea8cd3130c60943518c261f720f5c26d15361d0c514417982f204d433481eb06a119a63e58bee86a31adc0bc83510cd21f2e28a84b90faa14da35bc13506a22fbc334cfe703650d460bc81351fae0d4428a84b90a6e1d8c37f8e411c4e4cc21a8cc4514850ade2b786891d5e41e42d290fb23190abe59c890f14c107ae3ae81b283ab21ac62341798f96393c3e5817903660d2419482810616086c0ea82e910423784157918d03d6336a0eac0a306920ca4140830b043646dc0ea894105d23ea4752918d03d6169466d919b0d9d05e651787cb026a2fbc0d981790972145429b87631c821bfc1408329056e453c0e9821b0cd225342ed86b70cae0d42334c28111f20ba415742b791b237c45b7820b157d05e625c85150a6e1d8c3a58281065205e417481d305620abc15b865701da4b548458a40856f0ca48a7821b06920a048db88f9056e19a43388d8b1282183c8b348f98246043c6498f5d1c71074e194914f04360d2414091b703aa074c4a08c9322ce23e471c41798972145429b87650df21d8c3b082810652236480a82db02f1236650f820b13f105e672086ff05020ca41a490ed226a4b542e883f90106075439b823d236e086c4a08d8d091a05e403080d3019243bc02988d8945f3f6c3e5ca530f96418c5178515097214dc3b08e3d122b230480280b10186433c48a4a2f826a2e8480288b517ed1f2e52981b3026a2d545f784b90a2a14dc3b186ff0ec238f43e580b10186433c72c47cb9c821bfc10c82251b96) (ReplayFast.packedGroup 6 0x52403581889dc309a45094edf84d22622765c5171d7a4a6c456817326653a9641492b49cc339043a24e598d0649c2729c66f201939463ed87629c9312fc5c146cf85d21b3a722c66f244538ee4358c4a8d9f1a243674e278a16193a709c437014e17c4444801a9bc73bcc6e6c0390066034a676c0ab125e43f40828301240633b2253c527099a3ae43438c89094d095e1a78ecf22063da412b8f1084f709ec7ea4dc7886e029406c450d8a1a390c761923b121536f621e923c9b6b206c12e4dad887a4c6a25dc50b0975060e21b92d881d701ac0c180ea9b273c5c2ac8e749b1705049404d2d89c20df46968ecc9a631394177818c9a5b0fbc20c922f0011344e1a28fd499db00a405e923a8a8315046da4cb5868e34c23ddc4191d520e1c3dd4cb3a07a4192651c9e319450b261808f6484af095c16449e39966278c4094cb387760f1c1e48ca498d33404678816b18d132ae65a8c9b076a32aa651cca3196532f6020838e994345f49964731801e1cc22fec06d00ce00a22b5c5870ad617f264fc0670191319604f916a980b09e46324b97980a09e41368b96980b2db41378c0498c3019421e84d710b931160a5814111dd30fe8558c991eb930f60008fa298730bbc643474f817a42da084c28702121d3a61bd211004d30ce20980d697d710dc5b24bd590ee2cd25b2c3471e0206bc5b280d8977b3bd47c380d2870310c41c08416976b01c479a4a5785de295a5abcb5718ad2ec626584471d612e6e270800896cb054443b4b578c062e1a113c2270e3d2d5621884e306fa42ba153cf37054d2cd620c841b07120fc40144b338a3e3182253d227094d04f6079813c95a307a42ba4a959e4e0b62388c2e7068e1c42540c07123490ae615c90aa850b0c24142893486870d0c1a94a7b868e321a52ec21910ad229e2729364812f028c7ae88a7028a025a52dc111033d295e0a784d9031d022e1898335004e1ca4482851f06260cd40138db10b9e2384393808b01be38f436c81ac94a7139484381151f1e062a520c065005128be1408fbe8d9f0d247528fa9231e1b3a47bc07111ed041e08381170051288e09891e885a71a241a6821911a60b4c6468301050e3e72379c277167506fe190866124aa39ac90b41038de6040a0dec1bd037e1c7a48ac321063e254213fc31b06422552005c27f0015242630187ec91f314a448443599fae0d6245ec5251fd10d664ee835911f2245445e89b693fb0b744aa48bd9fd622f44b9843f062a25341a289fd1d2e0b6c3cf92b50ba21914300891f1e0a04c44694a118a0a11ea4fece97103125362db85ef0c91245648a89b69287198423149178642394a48ac26d133523f6812895a8ae715cc37e48f991ca26da3eac7d5073523961398988917b344c4f048b9865644f408588b18f02068a452c891132a2286139897e9123262413489b6907b4a6c70887b09027378c70983c319691f566ea87d48e831d044cd47fda61a376464f47d58b463a3412f47cb87d616741f147418c0627821acc359254e17ec3a089d52282261a3a0c359254e17ec3a0475b9326243c4b24741a2da38ec4c847258c06266a363c4d10a91169606f875e87f30b6c97b4359936e09e44ef430d9e223c047b481510f0236b47ae42e5854a47841fc830d02f204d41ac82e515a62ad456a8ee30ec639046e282711502393c54a42e587f20c3417282a502f204d47fa8821026216948ae833317c116965f28c33097e0e921fcc30d05ca0cac7fe435987f20c3609a817905ca0c3461590631dc61d843b18e3d1c8216946e28359154e2ad4540836f04e22b448028a9486b33b8c3b08e3d02f24ca45f0430d854a05e409a830d0d8e12e428a8ee30ec238f434490fb06b22a9c54a8ab50da70c6c16f87d48d8f2f945698bb7062a0ccc155851905be008461984c30d123abc606860b0c1e1c52186c2e51fce0a92172c2a502f204d41728c2b061a28f477187611c7a4ca48f089fc861b0a948f0813502f20b946158ee30ec61bfc7398e410ec238f418690ed07f216942ee893306522a049948b128b4b2b549948be887f30a9409a875a86b34ca41058b64861b2e6c99486c684131a248b38de10b4a0a041a4820885cb0a948f0813502f230ac18682e505020c8c7718763202a27f4772820b14450c3609a8179054a30ac77187631c821bfc3b08e3d0d8e457410590cf05f22d5c058835907f21b4c0cc80831b8a1aec722830c8da705e46e292a714210fe61fc8e7317750d66309835887f3416c52d42a582f230c43698179054a04d461587250e8205e477187610f5a12e43b18e410ed61cb41fc87ff1c7a37143e58b1316ca1f3c48a43f98a2e2fa419a8315092600848e988cd0cea0b6c32b83f917751d068318725826a05e415286d318563b8c3b087ad0ec612e43928e410dfe1d043ff8dc50f9622445b28e4f16251d065f48a5b062a3a2c40a91d317762ccc32b81b28e4b05e4152813518563b8c3b18e410dfe1d843d6851705da1c943ff8dc5254e2bc498b830c8e4b296c49f8e73223630dc2fb8bba8da705e415286d30e4a12e442d8ee315aa1d8c7208741156a1f2e19a92b50eaf18a475e474190b605e477187631c8237147bc8a808e4b05e41528135187a1c9413c8be48e4b418c369c2a502f21b4c3fe885b1dc62b543b186ff1c821b1c732853b1501)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c4221909d0546136c2498ebd1f02011c2e0867900ee1ba47bd448b96ce0bd424588b70b220de414087630dfe39048e992b50cae2dbc80d8afb105228aa45bc48b0a32136445b8a250aee09cc57d8afd0b5e249e317906e907b03849728a908dbf070454b8b6706660bd436f875785022084344834902620b4425782a28dbf2d9c199848b1ba6164425885a5a5ea20822c8cb9304ee2bda245caf504ee2e3a079c3330a321d843b18e3d0dfe38bc0d680f31c6103fe2de8dac81e74c4407f80f30db10a0e26c88b682e73714214900682db0ca419985190a6e1b547088762827b011c2d28196810b0c7499b8085032e00b409e405996b2266c070805905ca1d5c41e816d0916164425c82831d7d05b63ab851905ca0bcc2458927098612fc51086df0676352c0b9816d1e29249e2458590907b1d7402c475785ca1d5c191852f03fe2a8428b905f13ea24fc54c8ee51dc614dc54d892315251d5e4cd82e50eba2a5c2458591097212fc3ab8b8d05070a0c5144757897e130c17982e509160c8c36f875714421f6c1b2475785e60c8c14083651c8240544cb8a2a8dbf28b45c8892316f1164628c85370ec61d841798323067a0a044998fd51459122e82f82e480b3266c070852f05ca01642458a970b221d0c199915d145207fc51686df098612fc51046df8a3220f22c8c51905ca14bc50f893f03fe2da45b8850b10b62dac493864f1669122e7fa8e49152e14641728ff50a6e1d8c720832b16ce4274058850f21420a0417492b523a6174432b86970562029421b84c50836035c2c8839107e217f21d2c52f03ff3d64245405985ca038402c83a5153e2d8c36f8743066628ac516831503fd1b7e28c86df06521d5a54fca91153e27d455081bb0626145c76585ed8c5e16ba1d2c0e100b20b9454b85ed06520e945b1c4b9098612fc4938743145228865108681144d249e5b58b630d022da21d2c757104204c41d247578a32287c387c9331db517b628c82e50bda1c3c50f86df09861d5c14146df8dbe249a3abc68116c517b62f6870f8e861c3a02cc2e501c2016472b87571c92146429b876b0e5a3b1c5b34b6f9b8a18a431a931915f91d5e5488a9f15422a6418a81bb097e07fe3ab84da80b30b94850832b01c2107c72b810b152e392428c85370ec21d8c71e8e41104207fc6f0813100b238bc46e892796de37145774791884239822f6ca91132a2da42f685190f211c3e5048277145517b64ca8aef16d21f1c50f41b78c9e1d8a070c1b7109a03845ac41b781c206dc5b34355935e05e45dd4069886e01a2104c70f06a903867eb80e1036e2e72070c0e1233a08220adc15b1ed6459a104c0e1036e1d744db89270bda0822493c75d136e1d7486f85ed17de3b8c49387628bdb17b4172500d88522f5a7fcca3f0dfe3fe2802ca4718020dec5fd4ff9a23a2fb27e1c5b923153efe873886a9f5330944c34827a26a43b404188269f4710a432540e18e2203827bec4b117d903860db80e1109a3df27c7c9cf1d8a26227bec9b7054a310451f4f6f8d02292a713c7ff14c9380e5fd8e27180106ce72086ff064244d488d86bb010603b42e88e0281c306dc07082a5036503860db80e1036721344db40e1836e3dbc28b884d1efa213428b866f1f1e2fbc07081b316293e3e285864f0d021d8c4cf8bd681c312e40704f7d927e2fb27b7c84d17e93a964c484bf09862cdc4918b209bdb0dec5a34dd7897212c44f44723895e12e425b8d971399038619c8217063a442c75e84db0ec21d8c3b586050bc21c7c37f89050e4603840cb41b7836e09b45ac4069814a24bc034803301b900161c483870009025e1828fdd100e041427d8096966b1d8c4cfc4c30a6d25fe05385f12616006a29dc0bf248d0c3637f8e411d4906de13681b70e2214ec4bf830d05ca254a4bfc2a5133514ee59a82e51332267c0c9897f1d7e442c3b186ff0a76375a4bfc66f121e06cc4bf4b35822e04d20dbc711036d1b3e1948e52836f09b40db86ce932f3714504483d866a112a367cc41144911163a28a20836f09b447681b70a561b3a141c283086211144cb899e888b12e441e41b7888a06dc75f8f6f1efa1d8a0dbc3130cde0ba40d981b7095e3dbc3b186ff1c820664718808301da0ad495a85d11bd906de33782e9036e07c421084310f124c645bc483d89862dda222c437062606dc75f8f6f0ec61bfc718844501f2268c19a84db107a20a44bf444586262e4419a84db107a20a457a41b786260a0c7b787630dfe39040cc80831dfe111477f850b068e4ad42e8903d17aa055c0db444586263dbc3b186ff0332020c720850b017e111459a4ebf9f1e12e425f8b8c850712bc141899f1b2e265e25b8996850712bc25c84c31b2e2dda087c283021e03a475f4f9d9272467c48c4f8f933a12c44cf4f7d8dfe38c4874899a9edf44545c54f6784d22ce27b2c51714cd3d7e7718a6086c3130c1b04f4f8862365a79bc98b04ee279a79acc4b04ee2cda406c431017e3d7443b880c9e0f14544ed4eff82a20a0a2f6c437181e16dc2f686488efb1cfc7718c528d27086c3d7462185ca256a2d0c3150a2e0ca4800821d0efa180431088ad1d7a4a6c2d085990f6212bc16d8e410d2520f6189851706521df4300883d11593be609a89da9dd73b8c772c9330ec530fe2708744822f136461f8117187e) (ReplayFast.packedGroup 6 0x1d3472780c511db0b9409a8f0716dd22fe73f91ea818b0a343a680c50703030c5f54245876637fa111c4f9206105a626a90be818b0a343a6852f1c9e0a0447682e9246203140b480c31e9a15f40a884f709fe21dc11188bf1af6324c1c084ee844714bc425824504f2088a062c28106960cac0628f130fc11b7610c86dc840b08148fd42458a5e212c25884b91e6d0566061834b241e05640a98245172b21dc45f47fb86120c0c9214253a60621ca0b4c2e905020d2c1918f130fc21fec9218ed104a606ba0b2c16502d12e4e21489de971f12c425b89c691d30d2c10c913b065223a43ee4b799f86247a5b7c2e51f1a14e4503c7631c823e3a486c90d0c5218b470e490d9c4218cc70f4005888e142c7c983ef0009235e10c832921b9056e02d815a917f087c3d7489393ae1c8c4b2483f8ec21d8c71e8fd50dfe06ac8ab87ef12ca04ec09c875e8e9b3f6c3a647db95ca3714542474d8dbe09b43a689b68ea3325409e474d80ce1b7c070874c874b0e945fa474d84da082c55b473b8962276239cc52f137e260c32584271b8a26d43d48e570e7e212c29b424b84960b94487898c8d2b130c7a78c228c0f14643a885368c0b036c06c806510ed019e7ed80668b4311b40cb44f190aa2782259c06b14810a6e14d8ae0894334140c7423984722812249c6450c8e0f462d885e6855303b472240f9826a2bb44be8a0701f23d0425f868115cd03e607c8ae70a16193c7b98eda81f3447407c893f11261c0438284f108421d343d584611b8a43b41b98a8d0ba23e6214dc60315bd019e36f806704da2fba125c2e513a5019e033824a850710f4486424b837204d2099c2f50cde3dc408d85bd00e210f41e7918509424c72090c3370496434a08ec3210a32434c15185371cfa04f2085c329062a1d8c3b5829b0fb5019e08e86df16de04845f7833700ce395c085873b18a6473481485a11f11042e5f780671cae101c39d406780ce04cc62384bd04d2304c39c8b3880cf10dc19590a1083e042c14184af1ece17c4800897f11ba0aa42de806712190a0e19b82a3030204c44108c52843b16f4276807126361acc1d1818c810b146449f8537010a1d8a0e8c321096504ce19b85191b0a09a416d8b3909262982097c4bd025e283a090c1b9023a074409081330dbe038441f8ee104d23a920e8c133023a2dbc36f81d119321364156909d16ee02c419485f12002029c63288dd086e019406b41d1826604745b786df043a19bc2658a9f03a2043c34a8b76843b04cc08e8b6f0dbe42740588f590c0e029c1e84121823a0874090813316de1b7c30282830c0f181c32ec269166d181e5bb84bf1dbd0876090821c8c0b25243438fe3055a235c257860b0aea16dc8c082db0a320cdc6c24133823a2dbc09981b9136e181434084470996142c30384c317ad181e28c85370ec6245c51f46058a322fb44358ff90ec504ce36f82831eb204845f689b7097e087419b85190a6e0a8c3b08763117e2fd44db8b150f5a39044568133042e0c7c99c86070c0a1c7c32e86590ea92dde134833703022cfa5b7c0e115b6038436f811d16de19bc26581d1021e1a545b18ab68d2b0ca42f89001014e237421b903d0d2a03725b7c11d01c21b7c55b843716c60ca480080a712fe086c06e8c9f01b10ab64a486871fc6235c3058d9f0aea16dc355421d814a0cac20f84370be2400466b897f0476087415484d50b7a0ab420286b096c709a4541483f8652400405384370436036480480dc823b047441f8c5095eb0b944f6487b85ca25da41fc11d0dbe09c45f7473b94c21d0c4ed4591895e14bc4dd884b09861cea08ec6df023a09b45f9411d8dbe09c408e42399b8a27ca08ec0e1156e047409a82830a3228fc41f8be0823b038436f8ab70a32047411c828310de2fb451f8bf50aee41ca11cc2390d0226dc5fa8bd7064f130c40b4239936e2fb45fa84bf0471047619b851912921a1c08e8c9905060bd426c886f117e2fb451f8997097a2f5c218807110f621dc5108e651eb62c5422d83270b2128863cf87a91c7a1b8c0d58a232235047635f8519153e288419489b717da24fc51f811d083d2a7e29386870d02111c265893109463a6464b4a218a3226dc58a8bed0ea221aa484c5dd063e24224cbc3370a320a8c8698537008e02cc3b18e41132d287e17289ba932f39942a841039222040a493cadf0eaf10a4562411d865604745fa470f8e1e09c41348a8a8e1f2afc1358a7e8dbf01645ac40858dfe0212245c0711905016602c900b00b20bd424583290dbe2d9c3878757222206e414087b91722289c5c6816d0fb61ec4384911f091238ba45bc62f0c6a1fb23abc51906520bd48888757144a05b43ed84af096212f43b18539084206e45bb8071107b16f44864757a22214641948a2502da15dc49984b10ec614e40dc8b95124e2e4a387c6df01c20164245832915421c3c7298a988e1f145c17a911113ea124c25881b915351b7e070805905ea2a5c5b383330eae1b7a374c4b102d91b7e070805909162a5c5b391110652146441081311c5e1c2442f89331455164626c909f11c647e420d839511a9124e1948e510a6d122e02c81c1107a016407086df16ce146417a848b0372124c57a8b91171a0a045178a270a6238f43d68fd51c5e447c17f84890e1d124e3118333062a14641398af715fa)) (q (ReplayFast.packedGroup 6 0x3e4146874d0a5e0214156834d0c260d92156c28d0e9a03143f280850892043c1568591138212061398992889714dc3b08e3d0ec60cec75e910721e2490448285c10b2619dc24687471f0201dc1f64085821e03e4146874d0fca0314241886d09020212156c96704e625b2042c915074a146429b87630dfe390435d808512ca20a44c940858a3214dc3b08e3d0ec6245419d82ad248243c448289831372255c0238084874b24544b3897d102a253a179c0951f06029466d80c10cc504764e087ef12ca0ccc08e42ad8a3214dc3b0833b062a20e401041d9869a184c87d8ec10d0a179c7bb89410b6e1902087c0f9051a1d3417984af097212fc261810f1fea12041958c1b068a0a041748123014a10dc2de8f131f3a1ac2087c1d905e6130c25f84b9095e03e4146874d055a1d0c1d2866f021e3dbc31f8a4e874b29342258a68855b12fc25c80c5051a1d3429783a50bbe0ab40ff8aea855b12bc15686811e81177e573886d15c50e9606284b9097e130c257828d0e9a0e94337810f0bbe2b2431fc0950fad177e722868101da27ec17188e0874b12bc489844b15c5076617984bf03b20e947fa8bec874b076417984b9098612bc07c828d0e9a0e9431f85df20b6300c4918bde8c7f290c1568a48874b076417984b9097e130c07c80c5074a1464257828d0e9a177c285866f068a0a04174858d1faa1bf43b0879f0a72108420a837d14761fe45ed45df895e14bc425933f089716f417481231ea10e9655c8ab30d022aea179c2f30a320e94199844a874b177c0ec83a501f1177e17985190b2314dc3b08e3d051a1d3419d91072482157e0988675106d0bce17981d901f20314146874d0a5e157c57090fb1af61a841718d4a8abf07fc5604365a1f635ec760868509de1a742f3921285e7076406285df156d0aa62c98e411eb61934720832121da3d6c482871f0af217043aa40f981f20b940ec82a90ea626fa154c0c501f2076417288010a2a04d41548739062a09dc7d442a9922a30944c382771369076614687e50e9906ce4b1890f132103e662080c5051a1d340ec80f9036625ec4c88963137e14c471e8e2f02620aa441089f085530aa429841b381f2076417981b306ca29cc523833322b90d963a190050b2230020d9c0c505e6112407c8a0515d224fc77181b315c90bce07c81d9051a1d34179851906ca286c523831f0d1e20dc09882e30b9d0d9628c84830e8624fc5fd8e030cde489c3b1899f17b90bce0628ade81f303e40ec898904ee26da07cc1d9018a03e422482f30abe0d945068a1710be4ca22afc0c508921d0c49f855f16322c5c2c8cee3036719bc0d987628abf371432587a908421cfc77185910a6d0bce06280f9089218fc54389f31dc60dec3b18a850cde06ce17481b281f3076407c851905e6157c1b28a0d143a217c2fbce5d1c5d157e28c8743127e157c58f8a9f162d157e49f8dc50f521b8c88d80ed1c8a2fb2179c0f903b20bcc1b2827914190d9613b8a3e85e71464146874d0e860acc49f80ed1c8a2c5c1a2828105d24c9c6e242a9868a0a042af40f9818a0aa407c8a9f13fe2a0c6e287a915b21b8c3e342a9818a076415489f904ee27ca154c517018a076449f82a90f5237143ed8a7f0cde489c3ab85ae8553145c06286e30e7e446c154884883b307644ef81d9018a1d7419182f306ca17dc53c8eeb18c517de42d854d14e51686257869486cb28147758ae885e70764062875d05e614641b28a79127e317c337850b244e193c59a8c2686cb03143ae81d905e60cec1b285a1098634dc3408a508b431b2c1514365818a1d742a682f3940a2bb428b893f15ca19bc28592270c9e2cd456541d98eba07644c480c512e60d944f041d986460bcc0ec85a10efa17dc5a68eeb143917de42d8a170bee0aca3bec5190efa216c6f68a1c8efb285c49f8b408b4307642d08dc50efa1ea22d0c36505e50ace19085a083b32524146874d0d1e0acc0ec4365983e0d92179c323018a0bcc43d8a871dd627ca43dd32f0c7d0bce14082f306460314146874d01f2145c159887b10e627cc337893f15090ace347828105e60c8c33693030566132c753463f9b8a192c7d187a908421cfc4358ee30a6e2b8c500863f159123b6214853890f7031443d866f244e1d5c32540f9818a03e243dc9ff127e2b62424c86b15b120ee4b88ec512cd2006172813510f6274c57a898d0a3220ea331c4310cc51f4604a85fd0862035c06087d10051025610f80bd07e2025404047d7886217f406d80dd018221da389c4311d990a160608284889314543eb41d985020cfc191880103d2319a091c58d0cda199c3f0881b0bce247c7d540c5851a1d3472782e9051a1d34061828d0e9a3d34140828d0e9a48c409180c51dfe1634337834b03b200a410f874f04b61834166846483b307643fd825b04c20b34774891e882b142c389936108921052238c3351d95112622485e68247048c47642b59f1211c415a47fda4a61d8a3e7d30d0ffa37644248f3e87c30df421883e082470ba409142638a2e098a091c28d0e9a0314061866f0696048c06182811dfe48c45ca80288247142c1c4812303b21fec3e7847f089224d23e7c3890246488491f40c5851a1d345b780c505ca23a43e7824b140e0b941bc89d112ba243c4c54bbb940e14da125c2e5026a092c4af4b6f851a) (ReplayFast.packedGroup 6 0x207c07084f59a920de2237c00b1461117e0058bc088ab207c070444b82020bc2217c147031e321c03582871ed90d961438f5c85e312c4465423d8396282210bc0a1086201b406a41c1898612dc4dd41399b8a3002063c423159d017604a8605018221dc828802880171154146805d00b2031c00580e104d22ada063c00b051a0174070805908aa2d8c53f400b80160b9c042400b818e070409c800b051a017402c83370b49070604282f10017031c146805d00b2019c042816108aa002c09cc28d00ba019c258805904d202140e08bec8017145429b87631c8209a40058a4926620c7c091c4db0bc2112a005c5150a6e1d8c72086ff0ec20cdc151813921a602cc10b8321226a10bc0448f5b0cb2002a063c05d0f8a0a3402e8059066e021417a80670a2a120c23784b70962031c18a81c1095e058411e8b23142a21a40918364818f0a3402e806708de117c04284830382031a237c45f051a017402c808505ea019c28a853716ee1d8c3b08281141a2c7c1b3c3671265117e140828d010a0bd402e806709060c8c3dc845f22160de411e854d1429117e19e832305021d843b18fd51266287222ad00b010910be190813c885710a4525413d9c7a06b40de813c80bb02140e0808500ba0b9e1738a2e85e720e43b0423d968e12c45a640c7962e12c458c405d80ba031c0878a82818f017450980c70a320174121828d010a058419082f3066603cc257842b10d22d1c1b2867505ea0fdc59184b7047a2d02215c05d018e0bcc28c857703a210ac71792f702620b6c59f911f0cea3e7a179c519010a41ac58f8b170aee074488f92410cea04c442241238cea0fda063d05b00ba284c02e8243051a02140b0812301e62cdc04282f5095e0ccc28c81d1096212f4717813104961d8c29c80c716962c9431a8071144243b2125c3210dfe39048ef819681e70ccc19085190a6e427415187630dfe2414079813c82470174042906b16290176087812313fe048c02e810f04960bcc7b985368497416c087805d0246092c0428515047a2b6a125c10f0a6e1d8c7208dc515bd048e02e80850a3214dc3b18e410496048c18f93390d763b1432b857920d60bd413985d10a3214dc3b087ad1c7a28f421b83a514920cec8839241089631c433a8131148647e48c28e8c874b184c322412380ba048a179c7631c821bfc27a400b8a3214dc3b187610546434c482871f008e002a142c2f5129213643438eb90c2e18546468d9f24721ac2125c05d0a3214dc3b18e41010a3714091906b04e6291a091c31f0a3214dc3b186ff1c8220a435d405d821e01744ff828500ba043c56c890f095e021425884bd20d6048c1398ab28247021417a824b02462b4a142c05d021e02141428ae520d609dc55c4285821e017404284b120d6092c55d827715d1092e11e808480bb0174139828480bb092c179805c8247163409183a480bb017413987e5051a021417a831d0a3212bc0b08bfd118e0cec1b2867507ee2f6425b823d17ed0fde03886af1442413a1b2cf091ff61d4488f405d921e021428c84af096212f42bb81d104e61f9402e8bdb17be0ad688f924118e219d4675405d8fca0bd42de80711b5a08f46018be5248231c404a813100ba041c0c6421d887a0872125c2b505e6021417a836517da09dc298824b18bd0d9604282f509620a041a2823d06ca09dc5f7436598c63f5429842f3856a0bcc2988e3d0bed031e17a86871d72031c2548617073e063a179c08505ea12bc5f684b1097a2f5c0638bee856b41ac04242858fca28fa125c2811a2508f63478860818f25243438eb9018e32320ffd2410db243c20ecc03d205504be28c8f72823b11bc15a410f903e021207cc3790886117a062c34d234e0ca43c383290432029c04a88d7047a2f8c1428028810b02141468e4f0e99021607c852f03fe04bc04282e51fea03143ad89d6818b03e4042812f1fea092c08784b7095e031417281d905d20a04146874d068a04d4997845506763f5441f86fd0f3e14e448a86bb0af616f464b86751e12447c7fd813b090a04e43d887b50e4224141fb875f12b1043e062808505ca04bc7fa81d9051a1d343f28455021e04720ecc97112ce243c4a7412f810a0b94097873b1df104be09a8f071775043e146874d010a04d4062932f05ca14dc3b087630f5a390441d833b0546157c88f408581f20a343a681d9010a03e408783f5025e3fd41b282f313de224c25b842f13990bce07c810f010a04bc33780c5051a1d341b28449095e16442ef834505020ba42c68fd50ec214e42108415070e0bcc341926e8bbf25dc25b896e8b2319bc217837d0b1a10521b2c0f9051a1d340978085095e252422388a905e7247c14082e90b1a1fd42f382ad90363eaa097c085051a1d3408782ad06ca04bc1798b8f0f150d966eb8842825f03e4146874d0fca021429782ad109603140878365062a1124257834505020ba42c681231faa1bf43b0879f0d7209cc4c5812f074b16f421786b10d0624e45bc864286cb25d42588976855b021425780f9051a1d3417481230d1e1aba042c0f9051a1d340ec828d0e9a03143f282ad0892043c0428ff508aa0e942c8811c855b03e408780c5051a1d343f280851fea19bc22a894910da111c26588a91af2247c6bb8915074a146408e85370676441c26d8763120a164c326878c810b))) (q (q (ReplayFast.packedGroup 6 0x2c13980c9000e2c0c59784f50c0e2cb2048c115213203ac7968385012202a233bcec5257e1e7a075c115099a111c7198f2d03160624180809100ca03aa252c4a51d89100e21183750dc213cc20142298a2e08a232ec115099a4264796803d0122237c0548e3e8c132b9427a8aae8c0f0bbc52946058d7219845fd45c38b86182436d87828af71d8c720846f960a412459b4229866a0082064c007221e03240a28e55014a002c5f68b9d20921ea439f8537097a122c5eb41eba01a2fca064c00721fa0c0c497810501560294887850f028a07ac1998229016209f447f842109160374032903b019108a63d7846e83d7051400390fd060624bc08280ab014a07ac21b822904fa4b9a0f5c145000e24bc08280ab014a07ac04a827d08df00a403280d285e74ad4149c5d1196508a63d78a4101a9046614d8a96800f001c2bd846e800f04640038875001615ec08c860705e6001e303857b0c0a001c058800b045219749468bec8453002c2bd8605000e02c46c782290cbe124c08c422980160cec87890d30e1238f437f8e41226a19dc92a8b17052608a435d467784962e7a32fcbfd251a2e9a32ec519173e1b7c0e891aa8cb3146447f8539066e1d8c37f86128c8310843f1900c8c271b7c92a8b688c0f15ec3aa4605947e15ee33b80070a9a14640588333035a1c2471e87270af6002c4188b048af70ccc28c80b1035a0c343844109828204222a6c14504e62a0a249c4370c2643ec33f8492844f01c45aa4007800e046443a822686d31e7c34e84da800f001c1b4846f91662f821b4c145044e04640038ab700160bce6c781f307ea051484b8bf5162a2f5c091883517dd048e25b8122818f4bbc1279318800f001c136827315e5001e08c8227000e372c11080c68333108c5d540c78c26139483d84fd09ee1b242db90c90c81001e08c910d06d2031c28c800705e60664595891d0a72108c59041998332243c60584b7106a30aa179c00b160a002c179890f175212dc41a8bb685e70ccc28c85370a9a0bcc36a400786d2031c199851902c2002c6c7846f0af61d843b182731c7a1eb47208659143a38bc0d6906f1b7e1ae435d8605008e197c32d80068af714643038536818f0514005865d0ea62a0c7b9857b018e243c561457b8a721d8c3b5872d0af51d4e53e890f154d15ee37f93111c6243342bd8ad686d30464113887506d11c3e48e85368c97146425b86cb05ba2eaa267c91d10810da608c822706d219dc0f98519086e133c37f87630dfa38f471787290016192c18990d105ba20d45e0464b8a6e1eb442084891b7e3062303c605106a2982302c4b704e6283a1b4c437028a002c32e84cf0dfe1ca43b181f306d2129e41a8ada86d321045668aa505ba009a0ffc4cd0d0904663878bf302321d4c38781ff0ead04663878bf30e1e2c5408c87530e1e089c3ab84af0a32181a08cc3f502321d4c387875706d218145f943698a3214dc3b186ff0016216457f8aef10564d0c19b802d21a60a8c0598c3c8113146429b881701110466387811917e50c7625784b71e9e2f7208cc7570ea61c3c08c81ff962a14641b48be082331c3c58a81190eae1d4c387822703fe129c18e46079e9e181a18ecbef095e12dc7a78bd683ff025425782430016192c0ff84b71e9e0c745ce8bdf056637142369135005a03c40c6879e8c9714643428607a01a192a0ffcf4f0a32300c5ed808911d904663ab87530a321c3c29b87630dfe04640ff8b1d219a2fa20ffc1190ea61464387800b0c0e2c4c3ba8afe823307fc3ab87530a3214dc3b186ff0e1e089c005875b02322e923adc1ff0eae1d4c28c85370ec61bfc38782270016181457f811990564d0c04180ed02311816303875282330254344861700d60e24302811881131d8471e92410ec61bfc18e9323266e02243af41ff8e1e1d4c121875703fe146429b800b1b1e1d8c37f9135032e00b47208761173a03c46e2875a83ff146429b87630dfe1d8471e800b174a233c604882b268603f407881fe8ebf037c0c6475b963e063671e833b037a07fa0a5c2ef029606323abc70f147d1d560a28ab68ea705143878ab68ea3193c394473b906a2e1239cc2710a72247436f471f84e22892365c3130d951c3e13c827316791b6613c8a648d97173c2448c368d0b01c41be8431246a0f8c1cb8900894f111c2534227844e1a145f6469d9c7a1eb434acf0b24811a161138a3f00161a069468b9c844f19dc139868100162c120ccc3130666146436a85370ec21d8c37f819703320a3c1134659801619645054681a51a2cda33bc273142519be7ac87c083d71c3c0f5465d828a27fa32cc3330a320c3c16e8020899f133c98846359e8604b230bc2ef259e0d146c580288c0b3ef402245f799123b3a2f0c50b0a060fc425d45a5870e32322c8c5cd192115ee18b83350f32324208cc1190712368a0b9c4b702e505160a284e5050d082685580bf017624040a484cd1c7e0822143c81f050d15de0118bd0850f0bbc21741f389ca01c40f94209888e0ae20a2c209028a1db4780834705de13dc6438301050e22c20a2c57d1e9a030c27b84ff028a04fc3c08d3d14b600a22a6c00b178d0bae19883351459082640f83470a9a0bac104442f868e10ba2a6c81f0a9a2fb432e8b828a9b207c070928d0a99157e0358f5c8a9b15348598a608a9b) (ReplayFast.packedGroup 6 0x19942e341bfa1e62e220a3cda717e904fe189813f04921bf43cf925b1c6104fe14782912345006e00d881f156e04fc003801b103e03240a381bf15b24a347278aa8837f001c064881f09ca3d3c49380430ec614e428a84a68087142c05386ff1c8239a496a89170466010c413414781920c4c09f80070036207c0a38acf15be2b640df85db184a2aa422c812f08920ca4142808323261e1a0a3c313159e2b7c7d385db1e3230943d484f3025e112437183771d7238c41b98c89114d04fe003801b103e036455b80c9000e006c40f8219027e01c4370814715b24a34554821d865244ec9004147803604fc34d8006827f0324003881f20b604bc3be85390ec604fc734832915524a343ab833515cd04fe064801d8dfe38c40768e41000e139496a8f5b1d36456200dc01b003a46744428ab680b34a34623401d803a2adc00e801b110900760038147014e006c064819308aa0a34245813f04c601645b38bf5000e03240c98455051a04fc5eb8bf3050600720a3c01b028e0a3422a821c828f006c0a3821d956e2a5c14d8ae104e24c647d38ad4828f051c276828684133df45f741478192064c003813f0a5e1104428826300b2032422a831905de10bc1a390ad095e13942998bed0ec6040437f8195010603740358365187104fe26c82b921560824227855e80b342cc13181468037001c02c813f0be2006c21b8f991132060c2038498827f04fc02c418786621d5a09fc007027e032483282ef0d123abc43c84fd0a26182c2488657030e01c437084750439061e3be934f0a7101660c3828d08aa01641368ab6830f001c709818685072f5c25b8bee8413136415c90a9215614a4104856709f2140422782ff060e02fc31a88ef2571083642084231855061e1778187050608340e78ab7050e12bc2728bed128e11520c3c2ef030e0a0e03884ed0b7a0a0a0c3c0c9106a098c0a387831551051e06482ef050e42b40a384af0a6e1d8c37f8e3101da061c035836514f51e0e3be81bb0eae14e23becacf08462b123afc33305ba11ba34dc43d09c70d1410c80710212138c34d475ba49e456a34dc0d704b6079c47744e3818202f403884e31202042413e8385215e11f41f5814f21721a6c471475786321d8c943876a8e0f2f141388b9c8db303ac51182a28bdf3bdc3b785bb9b4e2d9a2b3c1490311090612090f885fb145c2b340c9800e0bf447580a31fba037406984f7084202c406485bb11fe0cec7bc906517e916ee064800705fa025c7bc8ab68193001c17e80972222028c74780c911d6037421e842101a602c47ee92ef0b7613dc83245bb958a2aa40978f9715b1092619c824885fb402c51f80c905fa416c36c413f981e3da478880bf017617bc09f824111de16ea11fcf71047d0bf617e900b147e1b661368a2485fb0324003881f05fa01c4886843d016202f406e809f13fe299c7fd86750c2d0bf652580c91eca001c06c8a550846299c3af85391d2e1d8206cc5f10036060c0538f9a8193402c00382fd11d6025c8888e8f0e06032406c86d917f62e9427a87568db314645ce877517c103665518abf156a39543ba40c985fa001c051870314ba444447586d901b22f145c480c9048d03662978707084e4bbc05880d88e0f09c45bd46d985fa001c7479111012e23ac36c860914ae2ba236cc00701460cb40ce80ed14ba025c475875b04e2001c747870685fb1b6451f42478666146418792ef0a72091c3b1876b05fa390439691d3052243423b6c421187d1d7e40f89fe8aab0c5428c88b70aaa3a023adc2710dbd1d5e52b8c008e0f2a641788a5715350366069870701b10f8e02b83e28bc313942938447208e050c0a685e081f312c407c41698b7a05a2099c86f02651d5609a8a1e8ea7142c5ea401f868a41fa00bc017003d10be40f842e8e9b10dc4bf473d895e278a0c1ce13030515c640f8db282f305e42b846d59f1a0d62173d11105cd1a4e04f88d680cf120c03346858a322cca33fc6df16b9197611280068b73058404244d7851a1d32250c28d00cd026e04d869280b30a3402c42a582c20a920bcc3f502f10b960b082e483030cc40c042bb868a0aea237c3131279007e00f8d3c872701c4271837d0d0a0f8c79883ea811337141c9808882e714540b9440386320404075422f880608bc647440399ba36a21cbc4a103210e4e34e879e828b01c426b843d221a037403c809d0152062469c8c61072e0e4c2dc83e881d714643fe8536800f402c00340c988420372003c00701d62c52003c0eb0192001c0a2865d17da051433f80eb1d8a178c3d387a90e7a1cfc201846f17ad051600381450c0e03ac5f64145828a03ac36d86d50cfe002c76287eb0f52108c39f837917422f6c03885bd1b7a078c95d46e18b7a36f236dc5150a322aea36ac67f01d6051436a8abf0a323bf43f546d5884e39543f546c98676434c2448ffa8cff03ac0648be081d703ac237883501d515ee29c876b0e5a153616e90d088df01c452b40eb862a153428c800704e603ac237857b00e213b4177818f02620b742e7457b800e09cc2a680eb08de14642bd8b2508463e5c3038b408af7001c139854d01d611bc303800b0a3219fc211857b0a7119fe27a8b2288df002c18a8519184a2c342378b0100e210f42de923d03c60bbc690446f8016146421185390ec63904303846e81d7)) (q (ReplayFast.packedGroup 6 0x400d851901920cec023843d0b7a031c079911f0cea0bbc1fb40f38f623a7c5f040c7800e0cec28c80c90a721dbc47f87630c0202c496a8643046a035a023c33b0bdd00b6000801b0a32032400381cf0a721d8c3a5801d17c22f5c5f684bd06ea115c5ce83290942110c07c836308c1007600d8519019200040e785390ec6390437f800709ca0c847ad86bb223644d432b85d101da020c6e7847c8003006c28c80c9000e007402380a70002416c06280f30842101c01687091c7a1c9c3b08ed90a6e12bc02185cd0496217c5e5402d8666146471781ad026202c4063904480031974064801b003a011c1fa80070002108405383330626146420380ff0242040c03884ed08de035c36c80b1035a1c2437f8e31005a09c42e6824b1c2e2f2a081c1030216120c250827103fd040e08186de8243089c3a640ff80361974064801d008e0fd400380010842029c27285e108aa03fc124810b84e20ccc60b8c5110821d5c085870681ff10846cb81be80030ccc18985190001011e023905b041a001c023905b0a32032429792ef0a7202c43b087630ed6411471e86ff0e5a38bc9888e311db204c404180ed05b6048422080c781ae019416940478192001c02380ff018e0ccc09981990942042c1bc8841182104ce9468c11084630a2081d28d170503fe02388750205011e28c80c90a7205841368046805b1b7c0808b82803b006c19980c90a32069c00381610a5e0074016824301fe029c06c81330842101c0b6807109da11bc06b80b1035a1c2437f8e3101da048410e81d110be17345e5421d814e01c406b80c1012a1a4c7cd8029015203a42968411215d05b600381610192090c0998421080e036404a80a70a32011c29b84af02da019403585e50c3e10642f985eb043a349c33387f4843b1e5467e867282db101c19985190192035c51080b11eb606b432b81d110be07c460e41338a32011c29c40ff800e00b410c801d00360ccc28c80c9026601c423782db02da14e410686e1043a001c016813300e2006c27680c9066611bc16d851902da14e400e8421041a03fc3708fb30a5e064c28885bd07ee28842d383a3256a04842e892df0c8608ec24d8e82841b09e4147416d8ec21d8c71e86ff1c5e38c409880ed024104ce016801d0036001c7278132827b247c49b4133906a03cc0cc85190192064c0998537041a227494682dd0d96306a099c1610192090c023c7630dfe38c43b08e3d1c5e390419983130a321d5c7ad804708b604f2079c0c90a3214e43b5872d1db20b6c3b186ff1c6203b43b08e3d1c5e04c41218161031612bc023c3330eae03ca016c01d0036001c023802d084205b403884ed044e011c0168421000e029c19980c90626146420380d70db202c40d687090a3204ca113c071014e17c42de80ff01ae190c02b8f6b09061284709416d80360074023802d0842001c05380c90e9a42440b641ff98964a345e2416d866614640d6909d0e1204ce125885f189500b61fa833301920c4c28c865d00034bbc29c87610ec638f437f8e2f262238c403a802d21aa1b9c4828000808f06e402384210266101c0b6807109da20f20b6c007008e032414d8199094205b425b84b1182104ce023810390a2031e03882850191011e0648519000e058497785390ec21d8c71e86ff1c5e4c44718804700ea037c016891d0dbe031c62981030dd22f1a090c071237d007600d800709ca089c223812104320074053886f1c2602540ff84270842101c099806500d6179425d89011f4202a483a8301046d04ce04a844701ae030425d890119e90076090822700360ddc1f1828f06ee108400384e3026600741bb4121844e120c06483130036001c25082910a16384c30e88050d160ae4205812105b61d4486841218c3a120c27286b30d5e199466585b50b3e167460b873b02420ebc6b442b9819214640db85388523006c11382b900e2120c25080c905221d7c1b2429189ca01c41488421080e20f215cc2910906128400ec01d0191089e00d800705721b3c1f180a7081602542138421085210bc11383930cc510be2aa8c18884f001c27280c90a3214e402187628817001c1f180a70c461394064840b084210a4213824980e20922213c7891756225460c440b8a321ce21f1c291084e155461842b98036001c15c80a707c602541bb8421081601c41c980d6881714bc0d3852d000e1b3c06c80950faa001c1bb8421080e139406485e50cd6102c0fe875f175d102e053850b00ca01ac48081e11e4608ec205847287c7001c15c80a7003613941bb8421085e01c41be822707c6035a217c01b06ee108415c801b000e10bc36f84550d9e39ea22ac50b014e17c47098ea90a021f22217c0c9000e0a347098c17099e314215cc01b05720ddc1478421080e10bc227c0710b7a22fc07f442f81923dc400ec01d05ba06660cc8bb2803b0c4c868801d0e51101e19980c90626146416d92eb212636c21bbc4e50a32032429c87610ec61dac71e86ff0e5a38bc7188edd1db10ae615c801a86cb39ec36f42b9857209b436f42b98522032414d80710ebd0a6e1468519123a14dc1068c130c963062148c519019214e43b087630ed638f437f872d1c5e38c476c813101da0b6c1e7801c851f03244288071000e1d7c7278bc4850b09b43af86de850701c4218824986fa002438984190f96) (q (ReplayFast.packedGroup 6 0x6041348c3f096e261209ac01b1141040e0628003086e145400d810309ea04d44be896513d21c8c38741358a2a0cd4099813502761d5c94485370d2a4aac365413b803609cc4a8413581b2000a099c4f50a2a120c001801b129e25d43ab8537095e3d3c2ef41038036011c27a8103133a09a44c54103818a011c0dd80bf020609a4091c5150006006c3ab8537108212bc7a789848207006c134895081e7030c6e340c580060e0406280c7803626da062c047009609a405fc01b1335012e00d8988808f006c0428e13000500b600589a8803b029421b8dc700960372001c2e50036273c016801b010a000c023801d0a320b9405f89af225630943b082f91c7a06ac0989078817f00b400e851900360b94081402d80060adc0234003803600b400d808505ca011c00e8519017e000c19f80c5134e26c44d7912b1f721d82062c0bf003a1464172801b018a011c00180bf20c6011c00e82e50036031c4ea8959011249a44c340c78a32031c3ba81b2818f0cfc28c8219252a1d84895926912c5000e05f801b010a0b9400189a7136226bc4a286de800702fc00e851905ca006c062804700360b9405f801d0a3203cc0019063018d000e00e801b05ca011c18c80030f9a2754301907312123c143d8813b0aa61b22001c3370a32000c19e82ed1c7a1eb413d81ad04a241ba05fc04720c6011c172801b017e275c4b2890f254e264a05fc04700360214172801d0a3202fc19e92a71ffa0bb413f89870602048c7ea89c30f3e385205fc047003a1464172801b067a4a9c7fe82ed06023f543cf8ec500062542023c01b05ca26dc05f8047003604cc04282e5134e007428c8315184a416c1aa4133803a1464099801b061e0b9436a857a826702fc82d804785ca006c0238133010a1b7c13889ae8267011c00d82e5003a146407982e5021709c44ef4047803604d417289db00360b944e7801b010a0b944d4801d003602fc1728eaf0d1221e4305804709ea091c4ec871502f102fe05f801b05ca278205fc01b05ca26dc05f801b010a007409a82e50216269c4e98121861e03fc393854c8217006c17280bf010a007409a812113560c5408580ff1d922602090c01b05ca3be4187810b05ca006c472410b817e007408589250ba20da495a410b817e007428c82e500363fcc4ad40ff8d3a20e411440bf80360b944db826d017d00767eb801c818b03fc4eb401d80360b944b9801d0ae2031207cc4f51371031600e81d5018a007600d82e512e6006c042813505ca007407c89a512aa26bc4d389ab06263aea07cc01b05ca042c4da80f90ea9042e00d813505ca3c1c081827913a9040e3ba89de81ff1dd44f840f9857a26fa079c9990eea2682063c95912a625944a28962803b006c172801d018e02144d440c781e6006c17280c705ca2392079c01b05ca1f741a88601136e0b944ad8027912a278200ec01b05ca009c00e40c7936a260c4878956804f031c00d8027008e03cc210894d181d03ce09a82e51e0e14e43108187136d009e00d813505ca3c1c079853912b6266c4e789b713c23a7c09f8729004d03ce3b1876b0e5a03cc07c89c1030e259207cc31b12b616444db40f38ed61cb43b1831b132a254c2c889a28193006c4b940c580360b9409a89db00360b9400e80c5018f006c17288a4818b006c172830501da0bc44ec40bf8036011a033c8a30475011e172899a808702fc7ab804d01b500b609a82e513b5007626b80e112d5006e8058001803a001c01680010192006c02180a7008e01c421880d70162019c062868117d9019e5fa851921e207445f64047800e00b402180d9012a0074000801b0a3203240f585390ec61bfc720804725aa39a47ad8499060208cc32b88271eee0bbc34486170caa075c3fa40478a3214e43b180472376197a023c2190a3214e417e8fa50ec5010e00e8007005a000400d85190192010c77b85390ec639041908e690652222c6f886051749010e003802d0002006c28c80c920b62fd47f98be0803b001c00e8043014e03ca021c4e5000e00b4000801b0a3203240218ef70a721d8c37f8e411cd24b5488d8f5b06521d6a021c01d005a000482d8bf505de011a00ec4e5000e00b4000801b0a32032400e80d900861d8c07c402d818e00b4000801b0a32032400380ff08620484081853717da082494680670d0103fe063802d0002006c28c80c9000e1d3407f810386421d843b186ff1c82184c88d8f5b066e2fb422d81bd132e2fca07fc1eb0a71031e003802d014e031c079c4e50505031e003801b005a031c00080c901e62fd42f080ff0002006c28c80c90a7214dc320831d180103fe28584e50ec6245c27e906481e7001c35f8bd70c3a201407940f98a7219045f940f389ca0bbc0f886570cd6332c7ad89190f3e1acc2cf892a818f10dc22a404780360cec276851901920fdc33a8f09223e04c43d88c9d079d00b601680710002011c0638ef70dc216f47d98204818f032419080010036146432e85390cb21d843b18e3d0dfe390430986bb066e02cc05a85d1035606f444c855117e5011e01680710002011c06384211dee1b842de838317ea45ec165860f1282155a063c0c909da01c400d8519000e14e43b087631c7a1bfc720911b226a3d6c07680830cae4c9423e8385021234c40a58131005223740d480b10101011e01684ed00e2) (ReplayFast.packedGroup 6 0x39c09541ff94ca298421585270d3236020cbc0a50842249c38983f1032e2b6a0d4c71307e2065a003c00712cd065e91a84c906fa0ffc2fe885d11e9044e14b8ec311810016293921f000a4d8474280ed0cae044a016c7030005002e0ff90190016000c82f801b052a06a4016820908be3b8c0cb8763183e282a0cbc1ff0a6a000c14a8449003606a4005802d127e0c841048f1f1dc61d8c37f8e41226a065c6e286bb0d72020c0768b070ba2195c91f8f77070e25047bf8574841307fc29a8003052a112482f82b7155e28dc5e78929127e12e45e580eb0a1603b47fe90651d5e1a24176830109fa1854644821c83530a54001905f0352082418d88b5041a3d7c14a800320be07fc29a801b0ec639046e286bb0d7228542e886570a163ddc7fe856f20f2419434482ed0602079c77784fd043b3dfc3568d910fe908362b48e730e0a1eac6e28b38841306a40ff853500060a54224905f056e22d41048ee30a6e29cc2d08c5a841306a415b800320be22d400587630dfe39cc5368a1b05da4af42a741a9852a000c82f801b13b606a41048421085227144ad84f50e922762104c01b000607fc14a89db0352417c29a8449001614e43b186ff1c820c6c27a86bb0bba25444c585cd0fe20bb495e8d9c8353000c82f801b03fe0adc0d4896283ff07fc0b082e509ae417c10480e10dbe28c414a8bc105ca0adc105837b1dc62abc55587630dfe390488d91351eb643b46e280ed0106195c2e88a7d24a24d5a104c1ff05ca417c104820d052a2982106d1e1052a07fc73987050f5643b42e886ff0ec608240b084d705ca0adc6288e65052a112459c8539014e4d5c2108888841347840ff8ee3056e07fc172905f0ad208243b18e411b8a08349538a08841b1d8c7208569056e082c9538238841328ac1058a04840b257c6cb89c883ff4a9c15b800703fe012c13589de83ff001c4cd41f1a0be000a0ebc4b911b5074628a851713dd073e026815e837f3abc305887905de1a241a4905b1b760b442db8d66833f3bd47ec819e837b0d047e341b3862e072c17082a083573d645f741a98a6a0a3424182ed1d5e41943448ffd20f2185427e84f7060204c44318ef3035606a4644926f0b4a11fa0d4c4830a5e06a425887e90cae12ac35686af0b6a13ba0d4c1a913cd06ae17289de835312e438d4199873a3f3c02b81ae830f110c4a141839cbe0e740bcc05701a505ce2de8437014a1e3c1be84e11d9a0f8402888c91e4505b608180e1021e15a438f410f805e040c070856914c9040e00d810301c2043c4d4413f80362762081d1e1004f009c001892f01da0bc400d89d903aa009e013802f0006006c081844b027e05b4063802f254e000c00d8047029610c44c58173138d05b64df89e702974a9c2be84ff09ee3d3404a8f011ffa0544649830310ee0e242478e77083904fe013802f003604fc4db899b09e21ec47208dc5254e262209fc02f0277006c4ef41038036256a013c5150036256c08189e10bda009a081c4f5005e1454001801b13e2279c19a87570a6e21042578f4f139503164ad89e1066a4a2442a899a808f030c5b2402f8006011c090802f0b7204ec0818fe7027e2a8c10580c4827f000c08180a5008e12e428a85370ec6390409d843705e5040e0238121005e04ec2dc80030206124c36f820b056e2a8a081c047024200bc25c85150a6e1d8c37f87611c7a04ec2dc8003086e4ca44fb893f226a2aac04181028277011c090802f0b7212e400185150a6e1d8471e813b20be04fc5518769174d04fe25c85150a6e1d8471e85b9062a4ca455882e3045104ee0238121005e12e428a85370ec6390437f85b9000610dc09f814b147224fc19091351eb643b47098bcd0cae174458787f7046204ea0a5c047024200bc25c85150a6e1d8c72086ff0b72216c55189f721da4a9c4148a7c827f12e428a85370ec238f42dc932915621c2c4fb402f8006048407080d900163f5c5ce80030242038402384b90a2a14dc3b186ff018610dc01781210006038407980d9001609cc505413b83c634ba090c0470972000c21b85150636048409d80a50a6e1d8c72082930d7504ee09082b7008e15a4090828d0006124c70981831a5e08f41368a3e8243011c1b784b90006145429b876b0e5a04ec82f8121027e052c5fa81c310a609cc546414b8972145429b876b0e5a099c188413f808e12e41b785150a6e1dac396813b0242000c82f885b119a2ada090c00301e6075409088cd0ada0cc45c8413b8636011c25c85150a6e1d8c72086bb0ba2000c21b813b06d635ea09dc0470972145429b876b0e5a15a4001813b01b204fc4818a48827f011c25c85150a6e1dac3968569026904ee09a8a4905d615b209ac8cd147d04ce16f8228824717f43c741218006417c0ea8bec808f3f5c02340c589261b7a023c01b010a26a400d89b70006006c0238437018a029427a89d902073abc832868910f2182c81e8ccb1efe179a062c0470006124c062801b010a10dc28a8e13065e13d408183330242048c25789d90a160d24757906510f2182c7e484fd199610541bf847a824714dc134891d12a5048600d89510246262a081c01b12d20cc40994047803626dc062801b0006040c02381c30902048400181c3003609cc4b340478036278427a801b019227641878003086e006c02381352246))))) (q (q (q (ReplayFast.packedGroup 6 0x3a342b0410d8326000c00d87df13da265c3ce84af08520812085c0210036135c085810d03ca06041184233987e130c525423190b629840018437066e00041188a4b09863af412790d28463132c1be85bd214633620c0c01b09ae008408581e510b6000c0f8823117822e740d4818109862eaa118c003014a07c400d84d70042042c08681e5086e0cdc000831b046206a422382330302099c10384af0e4e174481e912c84670cdc5eb84cb0986486415184db0cea04c42e8909f1d5108c60f8885b00062fbc0b98669030107960f28a3103d722d452f41e590b6000c0f880a50a1e07945df8b9d097e06020f2c8b5188e08d45f6410d8042042c42d801b09ae000c0f2810d03d628c45e081a9046107ae010801b09ae042c0f2810d10b6000c18d81eb14ca389c530879d08561ec4265879083d7216c00181f1046606a40f585550302130c60b41eb97e607ac3ce42338d6e2fba0f2c4bf116a205c5e2410d94be312c0f8855517d9042e00d84d70006256c4d481f1014a143c18d89b72246060408586b90d7641242578437005e195c2e889d913b6390c2628ea9207a04341c383ef0ea6101449840218036135c001800103ca10dc010820904662f1c19080011ce603dc38280eb0f5612bc2618745183100860f2800104120084533801b09ae000c00080a503ae2f1c19b851900021b4c10384c30ba2466460c40218036135c0f28209005e000411b88b514de000c28780a503e2000445a802117f9079628c801b09ae000c00081e50642082449f82371ce603dc37f870501d61d8c3d584c30a7230643b68c4c83cb00040f28a66846f00045e340218006008411ac68f041908ce0008c4d178e12fc201422d94ca08b452f4231978a0c9c5d5422f861e2202116c4bf102d08760f880c683cb07c400d84d70002079410e81c904122f1c001800104ce1cac39f822718b206a41b08c188353029421881a8844f0004629421d8036135c00081d704122f1c28c800104ce1cac39f886b1899082600d81ff800227820f2c00103ae2f1c00d800110a627820ebc1f1039300045fa41ab92ea13d44b541778d96351204dc2ed0135056e07b8d0a81c7000457040b38dbe265445a8b6881370cf413d406980022e2a005c00114cd001618d83370a32410c301879d102e1ec43d987b51e0a1fb42448487090a390448286c90bb2174c31887210d7202cc1f6865b0e8e07942cb40018002002c01780051eb22f02005c0690003002c000808480d300145e28279000a002c5ce404b803626a2002c00500d20b9424991e1013601a402585690cde3a22025c0690096026c0ad8f5914c1026e0028f590411001603482e5013615a473987050f56038c16f87431d120bec92681c9116a43b42e8822d02ee025413c935715162d2c0028b4482ef026c03480e31d121d0c19891e1152d038e034809b0ad2002c0d5409b80d20b9402580e305be075c0ff80c3012a38e409888b5013629b42fb800514e612e477187630eca390437c853b02a2324c95a817710ee0e242e8888e813701a417281ff012a075c071804b043a026c530800580d20b7c17284cb088e001204dc1d703fe08742fb80e300d209dc06182e500963b8c3b18e41256a174404d8a12843b01a445a804b14bd07fe02581d721be298407180690096145425c86d31449075e0eb804b13fd075e02580e3061e01a416f88b514be146442990d10b9e1cac098873f03fe14e20adc51510a612e436989f48137026c71c80a719260e2491f803f047504ee2658eb080d301a4081813b21be276a09dc00b0001038e005804b147d01a600d813b003625cc00d80690a32038c946891d0a6e14e42578b930243000c00d89d91e9e2712071c01b0096256a034c00b018d012e00180e3009601a4090849302b60b7c10e81d702e611243e086691b0908760ad88b501c6000c0258493024201a428780a500421a1c1068ad882b7006c025813b82423d644ed404b8006038c02588b502763b9c3818f348277038c02582df00060294146815b03ae112410e80090276082c60984c3103a3612004c44905be000c052830f0f8215b46c28729095e130c72086b90cae0024609421d81c6012c42980ad055d056e02588b501c6056c56c804b116a038c001850f014a311c343820d85be0c3c28c833321a2173c1038d850e5604c42e884af0e7e427c3f9853882b722d41468853015a056c304413b814a0cb48928fc104c9012e071813b005a09dc025402185be0c3c22487c1004212fc62340ad8a2a0c3c17282df09723b8c8bf80ad1b0a1d8c07682fb0e2e390414e86bb03924a920adc2771509038e00180e302b6075e3438527088e487c26584a307de0fc4498801311ea168c6fc841e82b7002c47d80c681c7000c28780a500360a34005852f03ae14ac1a78ee70afa3c447b4870300d2212c497815b01c6152c7518033007e1a2476782a71b26114c40690c309de3c3411791ed0f9e2c420ebc20903ad082e2188d2c8413002c0908bee83af0824005820b17de002c00d89b70636000c77187630eca390437c86b90cae083455b8dc505c222ac0eb80ed00c645145ee420d8006002c53f82e11156075c0768063228a2c42105c00b17de002c00180a506360cb40638ee30ec6390435d85d11cb62adc1058b668413002c00d852f10961b6c43f85368257) (ReplayFast.packedGroup 6 0x31435c40698002001c15280430636075c28b853709b61d843b185d11c7a1eb472086b90cae02cc0528437098a3aa41c383ef0002001c152800501e6246455b8f7f15a231c2021c31b03ae001c28b8001054a01a426180a50166010c1058bd68087000400382a5014a001404a850f052e010c76188f50ba2198c5ee900d1d0102ce47d800680d3075c003831b0a2e000415280050a6e136c3b18e410d72195c03480b30a1e044c05f84470996143434786ab08ee057478e84a8817f04e458c40b383ae001c42d81d5156d01a62e88007116a0004152800517f617740528b1700870cb472d4007800a006c003804312e6008c4ed4043800a006c001821d0086070c4724043843a082400d855513bd001e001850f003602140f88005020600bc021896d12f606ac13b8113000d010e01782090006143c00d80a5000a01a410e8113062a082c04d84b70085026e2aa89ca80d300bc10480030a1e006c0f8809b1fba0c540348f368137021407c89a480870014021911480d300141bc804381fe1d82002cfd7000202fc1528043000a038404d80690a2e032418782df066a2334394872b0dfe390439f8e7310d6289c6c28539095e130c2108444813700140ea810d00d2032400080bf054a001487e82ff066a145c0858161008602cc04d85ff11e223e40368168816702fc0b08043000a0384059830f0265043600080bf054a010c00280e10c3a042c03485171b1222345b38541066a08bc5c1410b817e010c00280e10a2a12e40348b6705be0cd46c240bf808602fa064c04316cd01a60218068818b195c4854043826a000406282a5000a0384064810b021e043421b81190a16010c01783390a2e048c73983190a6e1bf438284af09861eb43d586c30cea04ec2238785104a3d7443b847901b904ee61f8c12824704d400280e101920314085810f021a00041528119005e145c53081bd0f0a14dc0a980bb0986048c525413580020314152800501c20324085810f021a0a3408c850b005e05843b186ff1c8239cc530831b0d7206f422386570275046628b811910d60584146812902b6297a08cc7630dfe39cc0f5410d818a043c000810c821f042c00080c5054a032428b800501c2043c21b813502320c3c46687290dfe390473982330da5046609a811900020a9401785170a6e130c5f78a3f12462f5a09ac517023221ac19c8bed1d12297a08cc7630ed61bfc3968e730269043e00281d50216000406282a502c2032428b800501c200bc87e892f0bfe0bfc087886b0232130c6238c1111f200cc0b44119a22a0322087c76b0e5a233447d410b8002031415280c90a2e0014070810b0232043c0b68e730dfa1bfc3d687630ffe14dc62884c31246305a0b6c5171c4e1ec43da8e410e7e000415285370a72130c210818102da29420c0c421085605b618d8c3e821f031400280c90972205c08741198002187406281610192145c00280e1051a04a41168e7301ee1bfc68387630c0638ea085c10b00020314086d05f0549042e06280c9000a0384085810d1c4e1edc3968134821b0ce47398e890dfa369c468410b8002187406282a50192001407087031b12369c45a81d51e69031e69781ef1a7d03167eb80010216001407080c700360314001828d1c263b7a085c1f10036000c38188908193042c064800501c2082445a8001054a05841468c4d0a16043400580f72346195c1138bb10379043600280e104120324000856914cd042e064800501c20c6c10488b500020a94085810d023210dc0e4833111b23a243948f6514ea132c72086d30e8a3e1208cc00501c2082400081c906623a2438f8a78821b0384000856902da2922085c00117fa1de453740c980020824152905f0192000410482a5000a03840e488d90e561cfc771854118a5032600280e10412008645a800980023132002c0010036000c00280090dbe2a844b48517004227d473986ff0ec621ac29b8a99095e3d3c5494021800a00040048aa10a2e006c4b486df000607c454881bb061e099c16f872b25361cfc4358a99004200bc54d81a915263612010c00102310026002801b09ae2aa4002801b09ae042c5ba80c900420024001810d086e27fc28b8e730dfe1c143b187ab0a6e30fc79c410d821600840048339000a000408c88ad0f6233544ff410b800a006c26b8aa9000602940f880c90042002419c8517000a000418d8ab70da60b7c10384c32536174408c91991589032601080050036135c7258aa880430014064400981c6001600180050dbe008419d831b017e4574085800901ee03ac5c284c312462dca004c005144a000c002810b0a1602fc0f880a500121b7c11a8b66801307c4002802102160cec05f915d0dbe00245b5410b817e1b7c45a8b8281371b7c5c6822f16d5008603480058a32006c26b8003066e00840858321000a216c49f810d01362f044918bab098603ac75e85372432434c07787610ec60944154409b8042042c0028519127e04343a18321066e000c73980f70dfa03ac71e87ad095e130c878906f1e9e094404d8bd6821b006c26b8bbf0ae639ca002c01b09ae000c4d4928d13b2142c002802f13b6248c32784cb0f621c2488f906f248243c433a8601026202c40c084a8800b000c00d89a9251a2764285832107ea000427889df0f621e74002846d1c8210843fc810c8303)) (q (ReplayFast.packedGroup 6 0x96c13085cb03d21862017c34503ce3c9c901402d80022f0a010c0011891006e0008b3a8017000456e40098bba176c589400780022e1a002c00118ad000e5f880018002006c04240019fae00140258023000e000428b8021127e0c8400580050006012c06c8437005e00245d08b0917920cd423885310c021eb4247904d0612088433a926f004e16c432182e310f9009e2f385750b6e190a010c0050096002c017801b00120222000c0050096002c0178009000215da005c00700060024002800100d20c8400585170042008c0138fbf005a052c5e5402d800a01a401092a70046002422f80070016145c190800900d200140108023004e3efc0018001008e136c2e885dd0086052c58340278036040c4d540218016001c1908069001200140168021174a11c430087dd161a009c0118bce804300b40058517000e0c8402c80208113008c4d5406980122aa4016800b0096001c004800524d22f140038517127e0c840018009000a090c159846d01da03d40779135031a020c3b0879f0a6e14e46e284af098610845839261160101662d7862f08e1012e004802d1552001c0048743173900b6004804a804f3b8c1868762804300245ce4007800e0024518400b80022f1c004c007000a0084257801b0006002c0048437005a142c7a78059004e130c73980f70e0a468c3d5865721da1744034844708f611dc7588041024a006432486451d32183434584a880d300bc6094027800612bc7a7850b000a009c22389170f621c2415a801b000a008c4b94027805e009a02cc00300160084257802d1e9e00047698208805b002c9468021005a130c608802d001639cc38287ab21da174444c80098016000c01084af000a000403484b9098639cc07b86ff23461d8c32b80090a163d3c609844708f611dc0208159025e14e449380590566305a02cc00118310026034800b00424a34739805900123a2c38287ab21da174407b8003000a2fb401180430fb60acc625405989720162034c00b251a000c00d8021095e00b42858f4f00d2111c48b8763024207fc28b8b930a7101a6001801b000a00040e88069011212dc4f684291f4636642d7898d0ba2010c0e04089803601a400289cb1392011c2ef809b011226cc934898480d3000499d402d80164a3409f400b8042002c016402586360cd433e400b898612fc25c84af000e01a40058a4b0636000c003800508620df43a2879f0f561cb44668025244e02b451f866b0cca0cfc011881b252a27fa056c395268901a60038a5e808f12e408140278036276a012c00714c100860108517004a14dc7eb800504860c643b087630dfe20ac9a180fd01e20634739801b0002011c0138023105a26ea023c82d12d900967eb80248087029c73c40258042006c012402d803600b2010c0050002002c18c802100d2000c285801b000a000402189ef004604bc0db85368087006c0028001005e442c08189f10ec625f437f8e41123a20ac8768e651382020c2e88e791325008600583190006006c0028021008603dc40180eb0842011c05940699ce603dc37f80eb0ec614dc034802315c101a600082628087006c00089e913de100c011897c805b001c4ad4025805a0092005c007001500b6187800704520b7c4fe4025800e28fa010c0010ad2112c4f440078002001c15285b90042009401684b9098601a402181731759010e0d48baa804b008400385b9004a00b60218001000e0a940f880210b7200b477d8069086e02b419a8ebd0c02175426d40ad800e16e40108043000209cc5874069800e16e4010802d0fce010e0f880070b7200845ce4025897e2efa010c001000e0a94002802501e60084012806900860c3c00382df00020a94052802f086e3dcc0568335119a4a6c39387290c021eb4720904d0cea361489b84af098617443a28ea9207a190c5648f2912623a62010c005000e00943118043061e0b7c12180210a2e0cd4466929b0e4e1ca439587ad1c821cfc826886b0b2644dc8e985c10af2196c488877e8167000445a8ae6804b01a4003804300020a9401281d50166145c466872b0e7e02fc24181970a7102fe021800701662334395873f004a07540348ee315b502ce01281d5015b01a4071402580d2010c00380050166145c466872b0e7e21ac012802315b1009602180b30a2e001c16f830f2536180400082a5000a02b41a580c3035e43f46a58303004902b600380b30a2e010c466872b0e7e21ac3948e4100d22b8c05687da8167001c0218001054a02cc62f870304ee2d1a059c8b5000d01a60008007054a029402182df061e434439387ad0a3202cc8268675253618041998069000a4bac058923b0b9e04c437a8ed4816701a4003804305be0c3c28c85cf0262214c00082a5044e132c0d480a50a1e1a3c7978e8d0592068a034c001000e0a94052804305be0c3c86887270f5a1464034904d0cea4a6c300872b0e7e21ac002833325d602c42e7813110a6143c3d18c47016612bc216909f1d1a10c420b83d301a902ce18790d10e561cfc28c853680d3001c28c804305be0c3c868872b0e7e21ac4298001054a143c62e868f014a0832021c1f100860c6c0eb8007116a0004152800500d212bc25c84c3012a03cc5f6817317b62acc05985d10d7606943cf40b3888e10dc052850f098a106c81e838707de44b4202879f1262) (ReplayFast.packedGroup 6 0x424c988408f91de356202ec247026609c40df402b9fae00ac0f282488057188c08e823500ba090c1a580c3049639b473782510142086412d89351d1a00ac22082331c32023c2ed8120811f188c22082331c3208dc2ed815a8057089411a805d034e188c1fa80a726ae228c75a81fd19de382466f8cc1009201d401580b7011d08de311844103a208cc70c85db02a63a2c08140a1849608d402e8237012a188c7368e75018615f47a68f0116ca324c05080d307ba346a128c0c3046a163a125c7dd01a9047608e860103ca1f7412580d4846f188c11b40d581aa000a125c34b1c6d047608e82498c46473a123c26b04ee043208ec11d1b1102de05b86e683fb18cc70686330772330a08ece4f1e9a15f424f84ff09ee188c736823500ba39d408e804d1f7601cc01b8031083a11041198832823b3d342be849f0186188c11a805d1f76203c08e81fd0882103c069411d804613bc174811c847b382c3198e06847304440704235a01608d211bc1c90bf611041198e18846b3ffc311881f03b108ce21281ba841b08d40e8405d80d2083402e827117ad08be2be84f71fb908368f08feb0c46187402e8f5308a20834117826b165508be30186230bf609ac74a8e2c841b09ac59f405d917a3fac5c182311ea6188c22885fb1fd608347ff81d122a644cc0d382330d7e08bc30e8e2d111a289402e8af30d8e02340668ce0846708c42288f5322a63fac119884d046e08e486f8a2915ee3fb45ad4239945a2bf47f68b60846f2e0486f8b7c84673fac7a9823108a208347ff81d1211a2e2c3ae8b58845f08bc1188feb06de0d5a118c8bd045e08c48598feb170908c61188fff1fd6110c119899b096a4184292834f23e23fac4cd81a716e608d402e837507f62894284902511722bcc2528b58846b10d43b8423384623ffc7f5899b125a0dbc5ac81a1144a0b8c63942319fd62d9a117cfeb170508b627586b4845317ec0e48d86830f0ba4140872706ce1ca20bdca1301ee08a400d817b1516061c1168505205a2d4c19d851f1fca2d2c09b8f14845b284c00d822902f62a2c0c380f7051a05840948b451a02495425a84c10dfa2d2c5938e3d057e1a3c5a9924102623cbc63488e307aa415a0c3c4af09a213741188b4a82f7284c0bd9027095e134426e8a87030e2a120bdd05514260a340b08129166e03dc21c92550dfa1c0471e86f9057e08b468084d102f62ca43b48b24845b10e42608b2082f70b840bd4229803608a42579027117a2d14260845d164d08a65098d7b045a08a41178fd7162908c60c38b44845f137407b82df19f2221c3538d090cc23a2c5a342299fae08a2116cd7b051a058409484dd003508a6099828d14260cbc745825701f9089e0658396843b176c595420f841a2bec2f18b7e841b17742ed8af082df21c4636816f19e108262c185890c91081e0f085f483db01940f64205842207dc101820f1aa634cc6918f9118ed07fe28e81370f7d0006000919483e3000494841eb80024a0a0f2c00116ad07660008b9683af000460241d180020d620e4c0011661070e0008978838300044c741bf80022be20dec001153906ee0008c2c836f000461a41ab800227920d4c00117f106960008c4e834700046104197800229c20c6c001187506060008bfe82ef0004501417380022ab20b6c001157905a600089bc82b700045f3415980022c2a0a9c0011771052e00089ac828700045d1413f80022f4a09dc00113d504e60008960826b0004544413380022c6a097c001168504960008a448247000453b41218002296208cc0011469044e0008a6a821f000448d410d80022db2085c00113b904260008c068207000462140ff80022e6207ec00116a103e602d804d07c903d664287bd1af503ce10c92a91cb503c648f881b04c103be2bf8f4681d70d347e240e385fe3e2a070c0bf0005035600086f28193180474340c580022d2457c91db16a102fe13c802f805e02b4017802d000200bc531807710ea00bc0108001189e110c33081bf095e118a056c00118a901de0178077005a022c9468020815700041398a18811700045314077805e139403b828700160bbc27280011786315c0628c4e80ef0004531802f857e09cc017405d96f63fac56740438a3614c44878e3d0f5a4904878911f20de19e4246873700ee170a017c0ad0116314c0558b39005e010c275828715b5010e5e0805d008500be01780bf1fd62b6a05fc271170900be83b8271005e0cd44468b5b251241ba055d07718a1022e13c80be80bb09c427580a71022174402e833505ba331202ec4eb014e204421a85070a8613fc0558b5900ba122c008802f206d010e021928d1851010e13882dd011500be83b82ef068a0424386802f03ce003c02140bf9ffe41dc62c80ad017e41dc56f84eb05de031616e851b02ed02fe2759077155e2c34177826d16be0d1474b870d0dfa1e7c988911b1eb643b404180ed0cae17440c8818b04760b3440586b08167362c02e40ad84f241dc532404380d633a2017c21904fa00bc4778043005102ae28383708153000458590491685026e7e69154813304548d69087099a42640ec80ab03121bbc04c80a88113328c39e808910260efc6f3408987964c52042c0011636072c5d140698002305202cc10502860622025c88b20924a3c5fd40478d0612aa021c3450102))) (q (q (ReplayFast.packedGroup 6 0x353c1058d6c853b32dc10f8dfc841b278404ac20d0215007604a892f003a23d214dc2ff1e490a5e19a8004852b099c63b41c79d3a0bfc743417b838e08640bd41c998f207c463b407b80f60722149cd6d04d6353a0e4c40907e5055e0e4815683a7397c6ea80da820735c46ad8263037e040c6c141cb863e072c17080fb0cc21b940e9429189ba139c81b41ad83a20cec0d6828d11fa3f5c4db928920de384c1488e970dfa1c9c3cf911b24b64bda148c72513bd06b6812895b052226a40e8833b0a3e029c21a8293212206b2149c7091c7a385c39383f885233f5c4db428f8bc606ea081d3471ad103f607e890f02050a1e183927701c50a164719010850709f413fcd611ae607c46a9427d84fa092c1338d4c84fb357c1058d5084f700dc1c682298a0a4a620d5c4fb035507be18382ff0451065e3758d35032e05d46dc81ef1b4101a61e1806884d70f140344267878201a2132c3bf00d1098e1de806884c30f240344257877201a2128c3b700d1092e1da8068848b0ecc0344235876201a2118c3af00d1087e1d6806884170eac03441f1875201a20dfc3a700d106d61e68068835f0f2c0344197878e01a2021c277008505fe0bf8244832308c401540ef8c6e03ba0c4c00d05ed051619d8342812302440a24177868a19ea0bac3bb00d105c60b981c31d1205da0aec273038103160ae80c103ce03120b5c27d1e79059e139826d037d058e260806882b3137429f853d1f61055e74d9305239611ac338838f08f2391a026c04d0eee057a09fc27d04bd027e0c8817503a100fe01f809f1b9904969228162824706240b14119802200640394113998e044c0b3817118dd027e04f8e9d0e61044e6888cf302d631aa044c08907d601a207fc069115e356a078cfd7000503961ce8f6b0b663a0a064c66d0cce03c2031c06300d1030e09c80e502d102be1f4820b00d102ae104839080473f5c0114067901e01a2011cfeb005602b401188e900ce09cc00d40679fd6000a011c0af1e9a3fac01580ad01860d2c40f857102ae05445f58de303a204e40118143024a03dc0338bbd010a3432033ce87043223bc6e1863904b6034c21e806680473fac01580ad103e030c5f581d102723d342b88de3015e3da4011813f255a048a011cfeb005602b440f80c317d6074409c857102320d2c0da851300464a6c06480fe80470cd440f8feb005602b40618beb03a215c4057802306963a240cb836f022602ac74382190c1a18440d78464815f0d2c06181b509ee13f40118f4d1fd600ac056881f0ae20ba45f582c11bc607444908865093e086410f8bbd015e0564649843d038e18ec0f880d1199107c603480d3007a220c3e741a787ca069c03441a38f9e01a20c9c37500d1061e3d280fb0e3206ca034c0691fae2f5a0b7c6331b0501a60b782bf00d105be60c827902de01a48208c1682df305c034902700d2137460b8193087e05bc0c381a303a210cc4b741a38a3601a421f82e3062a4a6c6a586010d52191a0c3c33500d22b244e48c1b0a8e0b8c0c3416f82de27140c9c06920ee305a0c3cc73149505be171831525ee1f4c0d1816f14963a2c0c38bac82df14240c9902502de0a340cf8853257608d20b7c2e3062a064c19d87d3046a2eb49718c411819058e0b181d082cb21c40b2816e829704a4080814a835713fc2a2414b83a233e409cc2e305c2050a080c1f10272052c08081aa848f32847a5424590c60b5a11aca4f204a2c92117c33525c508a681180e2844f495473586bc839310ec0e44217862a0c7c0994119842e050c1898118842f0c3c18c812482f7038c12d413d929a04f20acc17b02b107c60f8802c8417091c125824504a232b20ebccc916790726274825700e2089c06d41af9e9a0b34432415382b23b140a94195912e0a2c0af414784aa3d5207fc1590232243c0a940c5868a2a52054c1470c4a189c3158e28811b023408683390211023619a833101fd00ae015808d0c460762015c02b003614d4054881f045e393c04580c50215039616e814a818b188c0eb8e8b005902a60468002805709dc112802b011a02a4092402b8c4614d41a580c3035e15f411484ff005623cc4978c41014a1c4c10b854a81531774112808d121e399422c815b0f52020c37180a90352447411a8168815314d4311820b0055023604680a90c460d048348e370056454c95381bf142605640618f4d103e378c0a881c105da18fc07b81c90bf60b8468740a9a0d200ac8a983410c46090c85992a7018a284c0ca87b10642072472084310d72195c1768c3f01520c8c140903f0e22490c43981270ab603920cac0c50e66284a046d153011639943d486e3064209840038fdb0a6a3d3440f802d0056054408580f70c7e065404681ba84c342cc0d28e650f3e1eb48ed91e10009095e038843b01b9094612583b11971092e1238245078e0ebc657424587960f2412242479956326c1e683b71bf507ae0f591ce846f35fc6408f331ac908ce1eb8e5e83fb176c5f041e59d660b1c25641a7834e230c42383fc82c731a40f2816302e2345a0f2cc7d02ce31b2096ce991f5a0064006818f03120bd409641a79186069c1df83a7195d069e65283b31bb5051e7168e2b0c62386a090c5bb028e2dc208ec5071b4a40f427f9038816f019403580d1019e22ec25940a18f3e1ea471e86e322aa) (ReplayFast.packedGroup 6 0x15d4144809c818300fc34786a1123208242c587a1032d013e00f803f009e1a7c323404f81920d1412e8309003e0bbc01f82d9009e191c1a286a5089a04ba027c25f01820974184802b02be03a402786a50caa04ba064c03f151d007e064868d0c22007a064c34501ae0324097c5b70c6e36d2064c34501ae032402740d78d064a7a064c91f0b161b02027c03f0c8d004e01580128053022c0d48227028500960028809000f001c002401b906a053c540401382e60aac56c40078056002c009801b015a09c4003401b80363f3418a929b05c6042a00dc0130c02001c89185d52569004e01081cb00520d1414b831506a61c9c94a87291c823f344608013015a09d400d4013862a051418187c303ce4a6c30088c10026029420f80d70fb21272009c315028a0ba41108345253618043a787c303ce07a40e881530fa60aac012818d002606da012c2ab045e0094027812e805323041a282db0186035419582810b1a0f6c47380c90d2e48543fd8253005202a478d8ef0839700ac00541c9814623ac06e40278b6e16c41e8891f055a009a048c0911069071e96286aa837b402c08541b9851e006a0d0d301007b00dc01e4191852e0ccc198905b0321067e99487690211067622184b507f5005e00b84b28333091414c403d807a03720c8c02b037900fe21f803f03133f5c0bdc01b04e6000a0bbc2730bc6056a046c2e30289013e72c871c807f013c01f905b0341013e01f808d087a013c06780d111464a740e3404f886e074421e808d1d1a013c03380939d36059a027c43f254e013c19480c305fe10dc0e8803f087a0234746863d0c763a1c066823b1d3607240318c750d5231f2027c437007e086421e808d1d1a084c033863d1cb6024c0bb403f811a00fc0278ead0ece033c21f843d1d1a05ec1ee88a303323704692417b887e10f421b808d007e4d7c2ac804f1d5a1d9c0678e8d05de01ac1c781991a8601f61088d60807f10fc04692a7007e4d0406980a3032100fe21e843700fa3a6c01f81d102cf018c8fd403f80fa4a9c21f843d086e02340bd803f047e06e4070407d887a02347468066807f3a34051832d25c23f740ce80d309f213dc01f91b921de01f442b8be303ca059a0bdc43f005502360bd8fdb02f60c9404680d1050e0d6a046c08d1ef205ee0bd843f000e10fc0cf408d887e10dc0bd8189039602340168fdb033d0236953808b03a200040468e890005072e0bd843f000d062621f900b000610fc805817b0042028c19688570312034c18483070436090417782ce82f7072c06780d102f5072e0fd863d0c7639c412f80cd01c5068621f900b0342000a0d9c219113e096a0d0ca5d1c9e2b1c03b419f84da000a0ccc19f0416355c0cc8ce2833f35fc6738199849e001a015cfd700560646010800282cf13bc1c881a2817706a40c08143039604ca020d065254e13dc7ee800080570104015409d92320b6204bc0fb0cc2058c37d81b28083010421a80a521fa0754479892f01ba0bfc2ff803319ed010601581a1012e028c020809d0d21025e05d802b8056010604b8040817740943b985090a4a393405d8fd105fe33dc01980dd087e17ec0cf8cc90ee614242928e4d01763f4417f8cf70066037421f902522a62cf41378190812f008c0b34041a2a6000a015c32d25c20c147ee80a3012e13dc519884f169e00ac0568347216632d400880330082241c06e863d087a13bc0cc81a283ef07dc1018d94854716642df8fbb039a077a039cd551afa082c6b14035873e156472f8051006a3f2c0f080731932134c0d580b68153190c05480ac81ab0354056426985460a94134824b1bb90a8e6f48e1d0416380214ecd5503e2358a14cc29d1bc90a563148e251c1e07c46fb42938c52362210fc1c918fa356c10f8d5e8393072403482511a99077e0ef80eb1e55098e63b826318fd09961328d5284ef09dc4c44245852606fc1228ca8852732c41328dde84f732146ad821f1ad1099e13d8cbb194e099c65f427b84f637a40da8dee84f709ac0348e1c843b177410e4105820a1dca134c2a51bdd0856462890104f500260048b1d0bba178c61741f3852631ea0ddcc7d049631e20d2cc7f052a31f2098cd5b1af601a4642410f9ab635c40df8d6881bf3ed446280dc81430a8c0508d53037e3582050c263046a353204dce3d0136002a043cd431a82082c6a34021810e006c010802301bd0086000800500420cd4045810f0626002c48782770a623f340dd80ad1c7a1eb4362904d086e164c33a813102164ca40508f5b0d7615e432685d70da104c62988e3d248204c442280df84d2001a010c08b005a3a2c08580bf251a243c13b8021037602b40f98834810f021c01180b4810f021c72780b584da001a043c08b0002002c0028087005a3a2c946810b0042142c05a80070ae6448c3fc8076816b001474592a10215021e00080870016001400383450432393c94a802d0e4e0b7497b40878016022c1898001021e00140dd8fcd0ae6448c88d8f5b042a30dc94d85cf034a164c06f80b5010d085632b80ed05b60a6468e802c8003000c7ac8001042a416c3e280be8003000c000905b042b09e405641a5842a3b62000c6bf041a478404587c5000600047ac82a9034a09b40de41a5a6960692154c26d0cfd0a9e34f86a50b6e225c48f42a584ce07c470242a39aba)) (q (ReplayFast.packedGroup 6 0x6c196800504320d143868e97124a226c75581e90f3e235402540058312007c0008109000600ac0b6801b065a002c0a1831b0a3e02b40868e6321fa056a000c01f000e007c14b800b031200040b0802b000a004c44d8170800b007c18a8001000a002c0c48e970272206200fc041031100762d18015802a3a42005cfdb0006002c0ec401580a205e2005c7e5003d00060858001002a1c0c0054015800600540de80d4802b00540008a5d2222028c7ee880709ee000c0f786cd03d50056000800300162974888832d0146186c4038f2b0ac6081a005c1bd02f5000600a801d201600043cd817b01c2000c005401d8056070c106801b81160c8400a8003015a360c0b7862d0fd900567eb8015003a030c00d8d4a803b00742cf8003003e463441081ea803f000c72780d480370ba4001817b03b2005400e81e70d521a9400f801b0dba029c5cd81290202342a00fc015003a167c00185bf0b06023c08c8130803700540e8801d0d520b0c1608003015a03d468c8d8d1af609e41ec84891e5e060200ac2ef003a006c0108055004a3f5c05e801f00e213b447b818f020e08e400a401f803e009601093410039008600e82ef0042167c0f6802501a6036c00180ad0882029c1ae805c804b167c276918d031d00861778021176a007e00e82ef03ce0d147eb859f000616fc0e68d8b003d00860108fd7000601c40698c4501a9008600e814103ce3f5c2cf80030b7e007e04780d4803b06240fc80c71016000c6f0800b9c9e07aa003c1eb0007000c05a80f08007001c0de8007048600ac00e80290c02000c06c8217001608340e181690276070419a906f00861edc045872d1882030c1a9400b800600fc00f800b0c920bbc1a2803f004e1a8c02388d319f6088a005c003007e0bbc67680d9005218341a280250b6e009c48c86af0512199c0a3832f0615000e01f801f074a001c0e880290c0200740018021062a00ac002800b03720db2010c6231c9e400c017401d8052001c3068611004a16f42db88350aea07440b489491c260572003c01d000e252434782e90052247c2db9180800f00942db85bd003a008409c8161000e050c0318029123e396414481a9054e025c0298132805300fc00f8644800f00fc00f83a5004204e40b0802b03220c5400383530162026c3934025807e007c3244021803a007c01f86490c8a0d747f78301054d007600f803f074a00741748e4f00420014015806d1fae085c046402180420074727858d007e007c1d28fd7005605b4084818102660cec0cf87090dfe009404581ff219a44d40d4815b010639643dd40259fae00fc00f83a5021200ac0b6833b1c9e0a041748ff5065606a41ed825300de02a433a8146803b00fc00f83a51fae05840158139005205b4084818102860cec34281371e42022c8018025003900a601f801f074a3f5c0158191000a0c541a980290e4e400c74b8170805300fc00f83a5042e00148d783df2535009601f81e303b63e1c7e9800d01ca069a00ecfd7200602ec0428133003e34ac00e81768043008400f80450c1a1f840164021803e011430686111996180432b8161007e0e940158fd70042022c801802901f606a40128ad8808b00fc3224029851a04e418d828d0d720a7c3d287ab05f61c643968353010a0a82010c0f72345007e078801f03d2013c014804520b6174401592b50f3e008472c86070bd2022c07e92bf00db09cc09a4045868a00fc49c80b2804301147eb8020808b416c2e8804f00524ad43cf87ad0322007c0f3803f05ce07240489067089e322c0028345235e1b1482686010cea1d3c6c5861709661e0408880448053416c0148315000a064402785d1256a00ac3cf87ab0e5a0d4c95f82e3038500a60278fd720b60d142e88109013a00a4036813280533f5c7279003005101b6015816d044a0c7c03686bb05024c9a04ecfd720b60424015816d009e007c0f48e590bd2179c099867702b5014e7eb803f1c9e04f48018e131cb2052a027c04f0c6e1a9435485bd003e0b0417482ef05b607a47eb85d1007e02740508e5900a63a342f3847d03a23d8c089894b04c208c465840a1842e01b40c890c6813b00fc09e90031cb2022c080893a80db05a4099814303521af4330818680a703b408f893b0115013e17482ef003e07a482d8fd7007e191c12c804f1cb217a44338d2f000e0212027c01f007e191c027825905d20bbc7eb905b0ba2014c8018dc703a2001c05d404f803e00fc323825504b20b2c17482c303d23f5c2e8804f0d56161c66582bb00a60cb46e3856a80a70084014404f803e09640f381e9007e1a9c26584d5089a432c2f38c8b034e366c0c2401f803e013c2e286370182014c062806d21960274265801f009e184402986370b8a030403680c521960274353844d0bce00fc64580a0813b0ba401f8f2f015e49d47ca8037032d01b6029801f009e171431b80c10c220ba41a2803f09aa155c35581c705120b640aa809d011201b40b585fc813b0ba4177803f1d46104c92787d1007a4cb2029d05b003e013c2e28637018218441778345007e00ac296809d0aae03242ba828905b2014c32886a7048e10447a5405380560a2c0ca81cf00a630cc07c40c98b163b5a04ec01f009e171431b80c10c220bbc1a2803f00561f5404e84ef1cb215d410480a0813b1aac057858702fe) (q (ReplayFast.packedGroup 6 0x3fc009c007008e0052000c047007e011400080411a06008c6178013000e011c02a81828027001c009804700ce01cc06780290416338c6668d57049e012437885948053333c2008d4c800b004c6b4820b1ab5000600085a9008e3a3402285590046000c0028027071632f41c78095006e00a2013c0470505001602380011d1a008c02285a90ab200141c58282800b011c7468045000602540138005197a048c160809e804f014c0258045008e033c0d88033009a00441c781c4800300bc00080cf0ac1000602280230ab2011c00085ad000a32f409182c5013d00060228563000e034c03f803f004600bc1218001003e15646178047030600241c5803b1895002603780531d4100060228559000e011c001800103060e640698009022e1cc41c78026805f011401180470072033c0178e9b040100e601f825f1711009612f80388047017c2cf8023019e097c01f80388047017c2ce8045008e0094011400f80da00d40078fde80831564010838a8047017c022859d0ab2011c10f838b197a014c04f804109fa008a02fc047007e16fc0038d590b0a011c01f804521ca001c0eb40398ac22e22012c0211d6e09ea00cc03f0031001e02380d1004a001c037806d00724d1c10f4039800e01b401280d1005f011c0134007804a03440228047000e00bc0298035043e00e4013c1a5004e09ac0da8d5080733a647d6812d024900667eb8bf2800f011c003807b0ac602a400c805507350066003807b0ac6156c0688025007e011c2df8066800f022c00c8503004a034401f8047268e087c003802119fe125a003c019008e00940689347043e00ac023802501a200649a3821f0a06033401f801f01061aa4351816500c200e40738127000e066c329878105623ad402f40198a06009406880470082019c24a839b073a159400c808308a501860108055015e125c0b24025808a011c3ac8fb50ab6014c03d8025009f01b42338502804b011c022804f01a200940688047008a3ebc0278c7f1ae609446b0404f809e3ed202dc045008e018400140598042010a02bcd7d1ade08d46b1403382fa00cc1a3815106bd00ee0b181931b6e09346f54027804e0692014c8630245009e6b980691aa500960dd81b504ae357a011c6a50159005e037805d004d002602e800300de009c0128e8d007e3d2400b8e9100fa016404c8d030f020274046807504ce0024088813f04da083a00bc05d000600fc7488d03004602140a4800300b6000400b803f00523a3474885591a0607840ee803b01a6038c0d9873080533a3476b40238046000c74885a70169008e0a6802325be000400180230052015c133803f022a046c04280bf201607f45f940578dae013e0428e348053000c00080db01ba022402b80791202037a012c025002f037c044400380020014177809f031e32f47338eed03e90006021802709fe13dc00180d1019e000400b40038052000c177802706ba00fc022806500e201bc1ce804f09ee2fcc03b80b1050500a601f82ef004e01c427f806b0b7e167c2cd802880070bbc05b800300d716040e686ae800701c4013804500d602dc7b0803f01864394177835d01a2033c2df859f000500a606880cf05de3d5416a8081028212ca001c04f04be09e409084fd00522f8488080b30bb6000c0fb8dd0805309e4090802917c2064c2ed8df2816f0bbc01380cf007e011402784ff09fa02ec6818e93017a03149af86c11f9649d405b81411a75031601f8045068a172474385f8817b0bbc2c380bc81770bbc013835d01a201ac03880cf007e0114032806f073a013c27f84f709fa0314462838f016202ec8438e6d017e347c48681211afe092c11e40c584d218cc13f4001820a0002061c2a3000103060ef8000817b08b400040bb842a000205cc291000102d61428000816708a400040b182ae0002026c04d000102be0ac8000815b284400040a983560002053cff70001028e08e8000814303ac000409d8f2e000204dcf3b0001025e6e48000812b20bc0004091a0b20002047d0570001023639a800081173fc400040859fca0002041cfe9000101f6812800080eb1dcc000406f8a420002036c53d0001018e263800080c3137c000405d89a6000202ac4d10001014e2828000809f148c000404b8a4a0002023c43b0001011621a80008087152400040418a8a000201ac53f000100be2848000805b141c000402b89d60002014cbfb04ea09bc58b8b6901c63a1a013c0011eea0bbc038806b005200ac6a180271a8900ae00080291eea0bbc038802b1abe00b44118d6b01be06fc6a8402d800210fc06780d1005a3d8c6d5402d8002334467280751abe01241418205054635dc12780b90dda1dec39790e51ae900ae00080291eea01c4030802b087e03440168ccf005e0a0c13e8d4d054608dc872829d080218a4617402f9ec601f2016c071049607c41028f631d36080c694402b8002208c06f802b1aba07c46a7402b846205d46a640299e660004038854900023a3401a8ed6804f092c0f88d411ec2351a00fc01f13bd008e177818a803f0254000801f004627847eb8973136e06b413b40259e060002010c4dd0001007e3a0824880371bdc00040139afa334c2008d528017139c00040078a0611a4095400587ce068a001cd151f6e1ad2000cfd7003e000c0058189005600040b681090286) (ReplayFast.packedGroup 5 0x804300060154005800d00020024354800f000e0144002400783e6001c13140038016000a004c0090016015400785ab002247aa004c009001d004600780550465003e000800d0016043a006c0010016008401e80ab0005002602a800b268d001e0f981af04c900161d086468007001c001800100b2001406f40038002000c02a81d300b2001c01e81a1017205bc02b4007800601540008102800b0004016809b000601540e98059007a02e41c880a3000a00c40658e6d000600ac7a28024800b00040028583033100167368fd700020014048801e800b00040d38005011e016406f80a506e600446288a65189606745f9400580a600b47da4003808600060018053000e011c004800103063f8400b806f00c6111c787847905ad000600480030002011401f8047000a3d8c01b90db071e0064008400580060004023800f001a011401f804721ca0012007c00f0006011401f8d871a06029c749400f800205bc00a85d100060004023800d8042009a004c003000e011c069800d0012008410f40098006001c02280470026060c2b1807f001100360078001001a160c2c48010801b000c006802101510046011801d003500360238045197a000c014809f05de01140238cbd00060e3c0068029002200240918053012e057a014c053009d003e00380d3008a00fc02380c304b2003c74d8ed6801f00fc00780470186019a001c03f008e000c0618029007e011402390e5000500a600082931b0d009e14a8e0d1bea07c47114023803a38a2001cd83008e0114001838b000200fc0138d030052004c31680228053011401f8f46804f361c3198000803718b471640038036360c000862d000200fc0018e6d003600742ac80471c5a103400980239bee082c707401d8c6618a4715401b808a001c6ac801b043a000200dcfd70afe011c0038d590b0a160c00080451b5e37d4670822b04f24c1c5894005808e03fa001c03f0d120302000c0050002011401f8047000600dc462838f0033029c7364003803600040078047008a00fc00280030126007a00ac03f00310016000803f008e030c0008015008e00fc0038045185e003c002401b807e000400cc04701850056022803f0bf6011c022803f0002340c78b8e9301420d3400c800701e6393c0778f47178a162400a8027006a006c00f82df010e019c16180cf0535005674681b2801f001c023801c800300540078047007e008c00080130006007c0228e9b006e059a007c03f008a011c00a8e9b000e1e4c11d81d680070114023800300b601741c5838d0aba156c0088453001d00560008023008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32208 : (runProg 6 (evenMask 217) (s32208,get4 s32208 0) p32208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h64 h72 h80 h84 h88 h91 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have u24 := (R (R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88) u128 128)
  have good : Claims4 f s32208 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4148,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z999 20),Z5067,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1943,Z5739,Z1943,Z1943⟩,⟨Z2787,Z7777,Z2787,Z2787⟩⟩,⟨⟨(R Z244 u77 77),Z4388,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5213,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2188,(R (R Z6789 u16 16) u80 80),Z2188,Z2188⟩,(R u124 Z3028 124)⟩,⟨⟨Z478,Z4600,Z478,Z478⟩,⟨(R u93 Z1485 93),Z5433,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454⟩,⟨⟨Z600,Z4953,Z600,Z600⟩,⟨Z1751,Z5558,Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4194,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z5105,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨(R Z2839 u103 103),Z7823,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z286 72),Z4445,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1333,Z5234,Z1333,Z1333⟩,⟨Z2235,Z6840,Z2235,Z2235⟩,(R u124 Z3088 124)⟩,⟨⟨Z504,(R (R Z4634 u39 39) u103 103),Z504,Z504⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5465 u39 39) u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2409 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3591⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4975,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1815,Z5602,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z7525,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4230,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z5141,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2077 u103 103),Z5807,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u72 Z332 72),(R (R Z4522 u39 39) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1394 91),Z5267,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2257,(R (R Z6873 u64 64) u128 128),Z2257,Z2257⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u91 Z541 91),Z4680,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1582 93),Z5488,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u128 128),(R (R Z7434 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5011,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1832,(R (R Z5626 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4063⟩⟩,⟨⟨⟨Z141,Z4335,Z141,Z141⟩,⟨(R Z1198 u88 88),(R (R Z5166 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2158 u46 46),Z5856,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u1 Z414 1),Z4564,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1427 20),(R (R Z5291 u39 39) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2282 124),(R (R Z7030 u64 64) u128 128),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3333⟩,⟨⟨Z565,Z4916,Z565,Z565⟩,⟨Z1659,Z5520,Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3758⟩,⟨⟨(R Z933 u84 84),(R (R Z5035 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1865,(R (R Z5717 u39 39) u103 103),Z1865,Z1865⟩,⟨(R u62 Z2752 62),Z7741,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1003 20),Z5088,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1954,Z5749,Z1954,Z1954⟩,⟨(R Z2810 u39 39),(R (R Z7786 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z264,Z4426,Z264,Z264⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5217,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2199,Z6795,Z2199,Z2199⟩,(R u124 (R u91 Z3032 91) 124)⟩,⟨⟨Z489,Z4608,Z489,Z489⟩,⟨(R u93 Z1493 93),Z5437,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3462⟩,⟨⟨(R Z613 u80 80),(R (R Z4958 u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1756,(R (R Z5562 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4204,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z5109,Z1105,Z1105⟩,⟨Z2047,(R (R Z5789 u39 39) u103 103),Z2047,Z2047⟩,⟨(R u24 Z2844 24),(R (R Z7836 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z290,Z4450,Z290,Z290⟩,⟨Z1347,(R (R Z5239 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2239,(R (R Z6847 u64 64) u128 128),Z2239,Z2239⟩,(R u124 Z3098 124)⟩,⟨⟨Z508,(R (R Z4647 u39 39) u103 103),Z508,Z508⟩,⟨(R u93 Z1531 93),Z5472,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3615⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4983 u39 39) u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1820,Z5608,Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z7547,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4238,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1152 24),Z5147,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2115 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R Z352 u103 103),Z4527,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1402 91),Z5271,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2270,(R (R Z6932 u16 16) u80 80),Z2270,Z2270⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z545,Z4696,Z545,Z545⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5494,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7441 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3707⟩,⟨⟨Z883,Z5015,Z883,Z883⟩,⟨Z1836,Z5632,Z1836,Z1836⟩,⟨(R u113 Z2714 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4082⟩⟩,⟨⟨⟨Z176,Z4341,Z176,Z176⟩,⟨(R u24 Z1203 24),Z5172,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2166,(R (R Z6749 u16 16) u80 80),Z2166,Z2166⟩,Z2982⟩,⟨⟨(R u65 Z447 65),Z4575,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5299,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2286,(R (R Z7078 u16 16) u80 80),Z2286,Z2286⟩,Z3375⟩,⟨⟨Z573,Z4923,Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5535,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3763⟩,⟨⟨(R u91 Z980 91),Z5041,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1869,Z5721,Z1869,Z1869⟩,⟨Z2764,Z7749,Z2764,Z2764⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4162,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5093,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1967,(R (R Z5761 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2820,(R (R Z7795 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z275 72),Z4431,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1311,Z5224,Z1311,Z1311⟩,⟨Z2211,Z6807,Z2211,Z2211⟩,Z3037⟩,⟨⟨Z496,(R (R Z4621 u39 39) u103 103),Z496,Z496⟩,⟨(R u29 Z1502 29),Z5454,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2381 u126 126),Z7265,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3489⟩,⟨⟨(R Z617 u80 80),Z4962,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1762,Z5571,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z7494,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4219,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5119 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u72 Z2069 72),(R (R Z5795 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2852⟩,⟨⟨Z300,Z4456,Z300,Z300⟩,⟨Z1355,Z5246,Z1355,Z1355⟩,⟨Z2243,(R (R Z6855 u64 64) u128 128),Z2243,Z2243⟩,(R u124 Z3102 124)⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨(R u29 Z1555 29),Z5476,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2440,(R (R Z7412 u16 16) u80 80),Z2440,Z2440⟩,Z3635⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4990,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1824,Z5616,Z1824,Z1824⟩,⟨(R u124 Z2659 124),Z7578,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4314,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1164,Z5153,Z1164,Z1164⟩,⟨(R u109 Z2128 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u72 Z392 72),Z4538,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1408 91),Z5278,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u124 Z2274 124),(R (R Z6939 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3317⟩,⟨⟨(R u91 Z550 91),Z4906,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1606,Z5502,Z1606,Z1606⟩,⟨(R u49 Z2500 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3719⟩,⟨⟨Z908,Z5022,Z908,Z908⟩,⟨Z1847,Z5642,Z1847,Z1847⟩,⟨Z2734,Z7723,Z2734,Z2734⟩,Z4087⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4350,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 Z1210 24),Z5178,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2177,(R (R Z6779 u16 16) u80 80),Z2177,Z2177⟩,Z2992⟩,⟨⟨Z465,(R (R Z4589 u39 39) u103 103),Z465,Z465⟩,⟨Z1451,Z5422,Z1451,Z1451⟩,⟨(R u45 Z2302 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3390⟩,⟨⟨Z580,Z4928,Z580,Z580⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5541,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3769⟩,⟨⟨(R u20 Z991 20),Z5053,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 Z1906 109),(R (R Z5727 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2776,(R (R Z7758 u64 64) u128 128),Z2776,Z2776⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4176,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z5097,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1973,(R (R Z5767 u39 39) u103 103),Z1973,Z1973⟩,⟨(R Z2834 u103 103),(R (R Z7811 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z282,Z4436,Z282,Z282⟩,⟨Z1323,Z5228,Z1323,Z1323⟩,⟨Z2220,Z6829,Z2220,Z2220⟩,(R u91 Z3044 91)⟩,⟨⟨Z500,(R (R Z4628 u39 39) u103 103),Z500,Z500⟩,⟨(R u29 Z1506 29),Z5458,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3566⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4970,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1811,Z5580,Z1811,Z1811⟩,⟨(R u113 Z2602 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4224 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5126,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2073,Z5801,Z2073,Z2073⟩,Z2869⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4516,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1359,Z5261,Z1359,Z1359⟩,⟨Z2249,Z6863,Z2249,Z2249⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z525,Z4672,Z525,Z525⟩,⟨(R u29 Z1568 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7418 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3668⟩,⟨⟨Z830,Z5005,Z830,Z830⟩,⟨Z1828,Z5620,Z1828,Z1828⟩,⟨Z2666,Z7591,Z2666,Z2666⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4325,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,Z5160,Z1193,Z1193⟩,⟨Z2151,(R (R Z5834 u39 39) u103 103),Z2151,Z2151⟩,(R u62 Z2952 62)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4555,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u91 Z1412 91),(R (R Z5285 u39 39) u103 103),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u124 Z2278 124),Z6964,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3321⟩,⟨⟨Z556,Z4912,Z556,Z556⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5513 u39 39) u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3738⟩,⟨⟨Z929,(R (R Z5029 u39 39) u103 103),Z929,Z929⟩,⟨Z1854,Z5710,Z1854,Z1854⟩,⟨(R u62 Z2745 62),Z7734,(R u62 Z2745 62),(R u62 Z2745 62)⟩,(R (R Z4092 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4366,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5189,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2184,(R (R Z6784 u16 16) u80 80),Z2184,Z2184⟩,Z3016⟩,⟨⟨Z472,Z4595,Z472,Z472⟩,⟨(R u29 Z1468 29),Z5426,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3434⟩,⟨⟨(R Z590 u16 16),Z4932,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1736,Z5550,Z1736,Z1736⟩,⟨(R u49 Z2527 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3794⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5062,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1934,Z5733,Z1934,Z1934⟩,⟨Z2783,Z7769,Z2783,Z2783⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4152,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z5068,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R Z1945 u46 46),Z5742,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2796,(R (R Z7781 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z247,(R (R Z4392 u39 39) u103 103),Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R (R Z6790 u16 16) u80 80),Z2189,Z2189⟩,(R u124 (R u91 Z3029 91) 124)⟩,⟨⟨Z483,Z4602,Z483,Z483⟩,⟨(R u93 Z1486 93),Z5434,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7196 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3456⟩,⟨⟨Z605,Z4955,Z605,Z605⟩,⟨Z1752,(R (R Z5559 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4195,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,Z5106,Z1091,Z1091⟩,⟨Z2041,Z5775,Z2041,Z2041⟩,⟨Z2840,(R (R Z7826 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z287 72),Z4446,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1335,Z5236,Z1335,Z1335⟩,⟨Z2236,Z6841,Z2236,Z2236⟩,(R u124 Z3092 124)⟩,⟨⟨Z505,(R (R Z4635 u39 39) u103 103),Z505,Z505⟩,⟨(R u93 Z1527 93),Z5466,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3596⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4978,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1817 u103 103),Z5603,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4231,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z5142,Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z5810,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u72 Z334 72),(R (R Z4523 u39 39) u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1395 91),Z5268,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2260,(R (R Z6877 u64 64) u128 128),Z2260,Z2260⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z542,Z4690,Z542,Z542⟩,⟨(R u93 Z1583 93),Z5489,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2483 u80 80),(R (R Z7435 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5012,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,(R (R Z5627 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u49 Z2693 49),Z7690,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z4070⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4336,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1199 u88 88),(R (R Z5167 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2159 u46 46),Z5859,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z434 65),Z4567,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1430 20),Z5292,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2283,(R (R Z7072 u16 16) u80 80),Z2283,Z2283⟩,Z3337⟩,⟨⟨Z567,Z4917,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5532,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩,⟨⟨Z934,Z5036,Z934,Z934⟩,⟨Z1866,Z5718,Z1866,Z1866⟩,⟨(R u62 Z2754 62),Z7742,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4158 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1004 20),Z5089,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1956,(R (R Z5753 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2815,Z7787,Z2815,Z2815⟩⟩,⟨⟨Z265,Z4427,Z265,Z265⟩,⟨(R u93 Z1299 93),Z5218,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2203,Z6800,Z2203,Z2203⟩,(R u124 Z3033 124)⟩,⟨⟨Z491,Z4618,Z491,Z491⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5438,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2360 109),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3463⟩,⟨⟨(R Z614 u80 80),Z4959,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1759,(R (R Z5565 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),Z5111,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5790 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2846,(R (R Z7839 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z291,Z4452,Z291,Z291⟩,⟨Z1350,Z5240,Z1350,Z1350⟩,⟨Z2240,Z6848,Z2240,Z2240⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z509,(R (R Z4648 u39 39) u103 103),Z509,Z509⟩,⟨(R u93 Z1532 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3618⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4985,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1821,(R (R Z5609 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4240,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1154 24),(R (R Z5149 u39 39) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2116 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2893⟩,⟨⟨(R u72 Z380 72),Z4528,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1403 91),Z5273,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u124 Z2271 124),(R (R Z6935 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u91 Z546 91),Z4718,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1593 93),Z5495,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3708⟩,⟨⟨(R u20 Z894 20),Z5017,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1837,Z5634,Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z7705,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4083⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4342,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 Z1205 24),Z5173,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2170,Z6756,Z2170,Z2170⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z455 u77 77),Z4576,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u91 Z1445 91),Z5302,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u124 Z2287 124),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3382⟩,⟨⟨Z574,Z4924,Z574,Z574⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5536,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3764⟩,⟨⟨(R u91 Z982 91),Z5042,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1870,Z5724,Z1870,Z1870⟩,⟨Z2770,Z7750,Z2770,Z2770⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4164,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R Z5094 u39 39) u103 103),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1969,(R (R Z5762 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2822,Z7797,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z276 72),Z4432,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1317,Z5225,Z1317,Z1317⟩,⟨Z2212,Z6808,Z2212,Z2212⟩,(R u91 Z3038 91)⟩,⟨⟨Z497,(R (R Z4623 u39 39) u103 103),Z497,Z497⟩,⟨(R u29 Z1503 29),Z5455,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R Z7277 u64 64) u128 128),Z2382,Z2382⟩,Z3495⟩,⟨⟨Z671,Z4965,Z671,Z671⟩,⟨Z1763,Z5573,Z1763,Z1763⟩,⟨(R u49 Z2586 49),Z7495,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4220,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,Z5121,Z1139,Z1139⟩,⟨Z2070,Z5796,Z2070,Z2070⟩,(R u24 Z2853 24)⟩,⟨⟨Z314,Z4466,Z314,Z314⟩,⟨Z1356,Z5258,Z1356,Z1356⟩,⟨Z2244,Z6856,Z2244,Z2244⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z513,Z4659,Z513,Z513⟩,⟨(R u29 Z1556 29),Z5477,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7413 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3637⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5002,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1825,(R (R Z5617 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2660,Z7582,Z2660,Z2660⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4318,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,Z5156,Z1186,Z1186⟩,⟨Z2133,(R (R Z5827 u39 39) u103 103),Z2133,Z2133⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4540,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1409 91),Z5279,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2275,(R (R Z6940 u16 16) u80 80),Z2275,Z2275⟩,Z3318⟩,⟨⟨Z551,Z4907,Z551,Z551⟩,⟨(R (R Z1629 u16 16) u64 64),Z5505,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3729⟩,⟨⟨Z926,Z5023,Z926,Z926⟩,⟨Z1848,Z5646,Z1848,Z1848⟩,⟨(R u62 Z2736 62),(R (R Z7726 u64 64) u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z4088⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4352,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5179,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2179,(R (R Z6780 u16 16) u80 80),Z2179,Z2179⟩,(R Z2997 u126 126)⟩,⟨⟨Z466,(R (R Z4591 u39 39) u103 103),Z466,Z466⟩,⟨(R u124 Z1452 124),(R (R Z5423 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2303 45),Z7180,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3417⟩,⟨⟨Z581,(R (R Z4929 u39 39) u103 103),Z581,Z581⟩,⟨Z1712,(R (R Z5543 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3771⟩,⟨⟨(R u20 Z992 20),Z5058,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1920 u103 103),(R (R Z5728 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z7759,Z2779,Z2779⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4186,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z5098,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1974,Z5768,Z1974,Z1974⟩,⟨(R Z2836 u103 103),(R (R Z7814 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z283,(R (R Z4438 u39 39) u103 103),Z283,Z283⟩,⟨Z1327,Z5229,Z1327,Z1327⟩,⟨Z2229,Z6833,Z2229,Z2229⟩,(R u124 Z3080 124)⟩,⟨⟨Z501,(R (R Z4629 u39 39) u103 103),Z501,Z501⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5459,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2394 45),Z7370,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3569⟩,⟨⟨Z714,(R (R Z4971 u39 39) u103 103),Z714,Z714⟩,⟨(R Z1812 u103 103),Z5599,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z7516,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4226,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5138,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2074 72),Z5802,(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z2872⟩,⟨⟨(R u72 Z328 72),Z4519,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u91 Z1388 91),Z5262,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2251,Z6864,Z2251,Z2251⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z530,Z4676,Z530,Z530⟩,⟨(R u29 Z1569 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7419 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3671⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5006,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1829,Z5621,Z1829,Z1829⟩,⟨(R u124 Z2668 124),Z7605,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),Z5161,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,Z5839,Z2152,Z2152⟩,(R u62 Z2953 62)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z4559 u39 39) u103 103),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1413,(R (R Z5286 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2279,(R (R Z6991 u64 64) u128 128),Z2279,Z2279⟩,Z3323⟩,⟨⟨(R u91 Z557 91),(R (R Z4913 u39 39) u103 103),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5515,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3739⟩,⟨⟨(R Z930 u84 84),(R (R Z5030 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1856,Z5711,Z1856,Z1856⟩,⟨(R u62 Z2748 62),Z7735,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4367,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨Z2185,(R (R Z6785 u16 16) u80 80),Z2185,Z2185⟩,(R Z3020 u60 60)⟩,⟨⟨Z475,Z4596,Z475,Z475⟩,⟨(R u29 Z1473 29),Z5427,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3437⟩,⟨⟨(R Z591 u16 16),Z4933,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1737,(R (R Z5551 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2528 49),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3811⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5063,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1936,Z5734,Z1936,Z1936⟩,⟨(R Z2784 u126 126),Z7770,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4154,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5069,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1946 u46 46),Z5743,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2802,Z7782,Z2802,Z2802⟩⟩,⟨⟨Z255,Z4402,Z255,Z255⟩,⟨(R u93 Z1287 93),Z5215,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2193,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),Z2193,Z2193⟩,(R u124 Z3030 124)⟩,⟨⟨Z486,Z4604,Z486,Z486⟩,⟨(R u93 Z1489 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3458⟩,⟨⟨Z611,Z4956,Z611,Z611⟩,⟨Z1753,(R (R Z5560 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4202,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z5107 u39 39) u103 103),Z1095,Z1095⟩,⟨Z2042,Z5779,Z2042,Z2042⟩,⟨Z2841,(R (R Z7829 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z288 72),Z4447,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1341,Z5237,Z1341,Z1341⟩,⟨Z2237,Z6842,Z2237,Z2237⟩,(R u124 Z3093 124)⟩,⟨⟨Z506,(R (R Z4636 u39 39) u103 103),Z506,Z506⟩,⟨(R u93 Z1528 93),Z5467,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3613⟩,⟨⟨(R Z722 u77 77),Z4980,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1818,Z5604,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3876⟩⟩,⟨⟨⟨Z87,Z4232,Z87,Z87⟩,⟨(R u24 Z1149 24),Z5143,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2107,Z5813,Z2107,Z2107⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨Z340,(R (R Z4524 u39 39) u103 103),Z340,Z340⟩,⟨(R u91 Z1396 91),(R (R Z5269 u39 39) u103 103),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R Z2263 u60 60),(R (R Z6880 u64 64) u128 128),(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z543,Z4691,Z543,Z543⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5490,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7437 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5013 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,(R (R Z5628 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z7694,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4079⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4338 u39 39) u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1200,(R (R Z5168 u39 39) u103 103),Z1200,Z1200⟩,⟨(R Z2161 u46 46),Z5865,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z440 65),Z4568,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1440 91),Z5294,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u124 Z2284 124),(R (R Z7075 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3339⟩,⟨⟨Z568,Z4920,Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5533,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩,⟨⟨(R u20 Z943 20),Z5037,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1867,Z5719,Z1867,Z1867⟩,⟨Z2757,(R (R Z7747 u64 64) u128 128),Z2757,Z2757⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4159 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1005 20),Z5091,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1962,Z5755,Z1962,Z1962⟩,⟨Z2817,(R (R Z7790 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z267,Z4428,Z267,Z267⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨Z2205,Z6803,Z2205,Z2205⟩,(R u124 (R u91 Z3034 91) 124)⟩,⟨⟨Z492,Z4619,Z492,Z492⟩,⟨Z1500,Z5439,Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z7204,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3465⟩,⟨⟨Z615,Z4960,Z615,Z615⟩,⟨Z1760,Z5566,Z1760,Z1760⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1108 24),Z5114,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2056 u8 8),(R (R Z5791 u39 39) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u24 Z2847 24),(R (R Z7845 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z293,Z4454,Z293,Z293⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨Z2241,Z6849,Z2241,Z2241⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z510,Z4651,Z510,Z510⟩,⟨(R u93 Z1534 93),Z5474,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2433 u103 103),(R (R Z7408 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3619⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4986,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨Z2626,(R (R Z7556 u64 64) u128 128),Z2626,Z2626⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4250,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1155 24),Z5150,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2121 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u72 Z383 72),Z4531,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1406 91),Z5276,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2272,(R (R Z6936 u16 16) u80 80),Z2272,Z2272⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z547,Z4719,Z547,Z547⟩,⟨(R u93 Z1594 93),Z5498,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3710⟩,⟨⟨(R u20 Z897 20),Z5020,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1838,Z5637,Z1838,Z1838⟩,⟨(R u113 Z2720 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4085⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4343,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5174,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2175,(R (R Z6764 u16 16) u80 80),Z2175,Z2175⟩,(R u124 Z2987 124)⟩,⟨⟨Z459,Z4587,Z459,Z459⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5309,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u124 Z2288 124),(R (R Z7106 u64 64) u128 128),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3384⟩,⟨⟨Z575,Z4926,Z575,Z575⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3765⟩,⟨⟨(R Z985 u84 84),Z5043,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1894 u39 39),(R (R Z5725 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2772,(R (R Z7753 u64 64) u128 128),Z2772,Z2772⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4168,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1009 20),Z5095,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1971,(R (R Z5763 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2828,(R (R Z7802 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z277 72),Z4434,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1321,Z5226,Z1321,Z1321⟩,⟨Z2217,Z6812,Z2217,Z2217⟩,(R u91 Z3041 91)⟩,⟨⟨Z498,(R (R Z4624 u39 39) u103 103),Z498,Z498⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5456 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2383 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3559⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4968,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1799,Z5576,Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z7496,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4222 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨(R u72 Z2071 72),Z5797,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u24 Z2856 24)⟩,⟨⟨Z317,Z4467,Z317,Z317⟩,⟨Z1357,Z5259,Z1357,Z1357⟩,⟨Z2246,Z6857,Z2246,Z2246⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z517,Z4660,Z517,Z517⟩,⟨(R u29 Z1557 29),Z5480,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7415 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3639⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5003,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1826,Z5618,Z1826,Z1826⟩,⟨(R u124 Z2662 124),(R (R Z7587 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4319,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,(R (R Z5157 u39 39) u103 103),Z1187,Z1187⟩,⟨Z2136,(R (R Z5828 u39 39) u103 103),Z2136,Z2136⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4551,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u91 Z1410 91),Z5281,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u124 Z2276 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3319⟩,⟨⟨(R u91 Z554 91),Z4908,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5510,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2504 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3733⟩,⟨⟨Z927,Z5025,Z927,Z927⟩,⟨Z1851,Z5649,Z1851,Z1851⟩,⟨(R u62 Z2742 62),(R (R Z7731 u64 64) u128 128),(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R (R Z4090 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4354,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5182,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2182,(R (R Z6782 u16 16) u80 80),Z2182,Z2182⟩,Z2999⟩,⟨⟨Z470,(R (R Z4592 u39 39) u103 103),Z470,Z470⟩,⟨(R u124 Z1455 124),Z5424,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z7188 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,Z3427⟩,⟨⟨Z585,Z4930,Z585,Z585⟩,⟨Z1723,Z5544,Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3773⟩,⟨⟨(R u20 Z993 20),Z5059,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1924,(R (R Z5731 u39 39) u103 103),Z1924,Z1924⟩,⟨(R Z2781 u126 126),(R (R Z7762 u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4187,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z5101,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,Z5770,Z1975,Z1975⟩,⟨(R Z2837 u103 103),Z7818,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4440 u39 39) u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1328,Z5230,Z1328,Z1328⟩,⟨Z2232,(R (R Z6838 u64 64) u128 128),Z2232,Z2232⟩,(R u124 Z3086 124)⟩,⟨⟨Z502,(R (R Z4631 u39 39) u103 103),Z502,Z502⟩,⟨(R u29 Z1508 29),Z5460,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R (R Z7382 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3570⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4972,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R Z1813 u103 103),(R (R Z5600 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z5139,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u72 Z2075 72),Z5803,(R u72 Z2075 72),(R u72 Z2075 72)⟩,Z2878⟩,⟨⟨(R u72 Z329 72),Z4520,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u91 Z1389 91),Z5263,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2253,(R (R Z6868 u64 64) u128 128),Z2253,Z2253⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨(R Z536 u27 27),Z4678,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5484 u39 39) u103 103),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2466,(R (R Z7420 u16 16) u80 80),Z2466,Z2466⟩,Z3675⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5007,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1830,Z5624,Z1830,Z1830⟩,⟨(R u124 Z2671 124),Z7612,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4327,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),Z5164,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z5842,Z2156,Z2156⟩,(R u62 Z2963 62)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z4560 u39 39) u103 103),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u20 Z1424 20),(R (R Z5287 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2280 124),Z7017,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3325⟩,⟨⟨(R u91 Z558 91),Z4914,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5516,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3741⟩,⟨⟨(R Z931 u84 84),(R (R Z5031 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1857,Z5713,Z1857,Z1857⟩,⟨(R u62 Z2749 62),Z7736,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4378,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1261 29),Z5209,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2186,(R (R Z6786 u16 16) u80 80),Z2186,Z2186⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z476,Z4597,Z476,Z476⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5430,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2318 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3451⟩,⟨⟨Z593,Z4936,Z593,Z593⟩,⟨Z1749,Z5553,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3814⟩,⟨⟨(R u20 Z997 20),Z5064,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1937,Z5737,Z1937,Z1937⟩,⟨(R Z2785 u126 126),(R (R Z7775 u64 64) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4155,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z5072,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z1949 u46 46),Z5746,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2805,Z7783,Z2805,Z2805⟩⟩,⟨⟨Z256,Z4406,Z256,Z256⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5216,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2198,Z6793,Z2198,Z2198⟩,(R u124 Z3031 124)⟩,⟨⟨Z488,Z4607,Z488,Z488⟩,⟨(R u93 Z1490 93),Z5436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R Z7198 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3460⟩,⟨⟨(R Z612 u80 80),Z4957,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1755,(R (R Z5561 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1098 24),Z5108,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2044,Z5785,Z2044,Z2044⟩,⟨Z2843,(R (R Z7831 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z289 72),Z4448,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1344,Z5238,Z1344,Z1344⟩,⟨Z2238,Z6843,Z2238,Z2238⟩,(R u124 Z3094 124)⟩,⟨⟨Z507,(R (R Z4646 u39 39) u103 103),Z507,Z507⟩,⟨(R u93 Z1529 93),Z5469,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3614⟩,⟨⟨Z724,Z4982,Z724,Z724⟩,⟨Z1819,Z5607,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7546,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4234,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1151 24),Z5144,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2110 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z343,Z4525,Z343,Z343⟩,⟨(R u91 Z1400 91),Z5270,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2269,(R (R Z6882 u64 64) u128 128),Z2269,Z2269⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u91 Z544 91),Z4694,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5493,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7438 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3704⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5014,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1835,(R (R Z5631 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2713 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4080⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4340 u39 39) u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R Z5171 u39 39) u103 103),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2164,(R (R Z6730 u64 64) u128 128),Z2164,Z2164⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z441 65),Z4572,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1442 91),Z5297,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u124 Z2285 124),(R (R Z7076 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3372⟩,⟨⟨Z569,Z4922,Z569,Z569⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5534 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3762⟩,⟨⟨(R u91 Z979 91),Z5038,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1868,Z5720,Z1868,Z1868⟩,⟨Z2763,Z7748,Z2763,Z2763⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4160 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5092,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1963,Z5757,Z1963,Z1963⟩,⟨Z2818,(R (R Z7793 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z270 u8 8),Z4430,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1310,Z5222,Z1310,Z1310⟩,⟨Z2209,(R (R Z6805 u64 64) u128 128),Z2209,Z2209⟩,(R u124 (R u91 Z3035 91) 124)⟩,⟨⟨Z495,Z4620,Z495,Z495⟩,⟨(R u29 Z1501 29),Z5442,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z7243,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3467⟩,⟨⟨(R Z616 u80 80),Z4961,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1761,Z5568,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z7490,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4218,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1111 24),Z5116,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2068,(R (R Z5792 u39 39) u103 103),Z2068,Z2068⟩,(R u24 Z2850 24)⟩,⟨⟨Z298,Z4455,Z298,Z298⟩,⟨Z1354,Z5243,Z1354,Z1354⟩,⟨Z2242,Z6850,Z2242,Z2242⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z511,Z4652,Z511,Z511⟩,⟨(R Z1552 u126 126),Z5475,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2435,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),Z2435,Z2435⟩,Z3620⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4987,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1823,Z5613,Z1823,Z1823⟩,⟨(R Z2649 u60 60),(R (R Z7560 u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4251,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1158 24),Z5151,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2122 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z386 72),Z4537,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1407 91),(R (R Z5277 u39 39) u103 103),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2273,(R (R Z6937 u16 16) u80 80),Z2273,Z2273⟩,(R Z3263 u125 125)⟩,⟨⟨(R u91 Z548 91),Z4904,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1595 93),Z5499,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2497 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3715⟩,⟨⟨Z903,(R (R Z5021 u39 39) u103 103),Z903,Z903⟩,⟨Z1845,Z5639,Z1845,Z1845⟩,⟨(R Z2731 u125 125),(R (R Z7717 u64 64) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z4086⟩⟩,⟨⟨⟨Z182,Z4347,Z182,Z182⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5177,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2176,Z6771,Z2176,Z2176⟩,(R u124 Z2988 124)⟩,⟨⟨Z460,Z4588,Z460,Z460⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5420,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2290,(R (R Z7162 u64 64) u128 128),Z2290,Z2290⟩,Z3385⟩,⟨⟨Z579,Z4927,Z579,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3767⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z5046,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u109 Z1905 109),(R (R Z5726 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z7754,Z2773,Z2773⟩,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4172,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5096,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,(R (R Z5764 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2831,(R (R Z7807 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z281,Z4435,Z281,Z281⟩,⟨Z1322,(R (R Z5227 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2219,(R (R Z6817 u64 64) u128 128),Z2219,Z2219⟩,Z3042⟩,⟨⟨Z499,(R (R Z4627 u39 39) u103 103),Z499,Z499⟩,⟨(R u29 Z1505 29),Z5457,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3564⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4969,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1800,Z5577,Z1800,Z1800⟩,⟨Z2600,Z7498,Z2600,Z2600⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4223 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),Z5123,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2072 72),Z5798,(R u72 Z2072 72),(R u72 Z2072 72)⟩,Z2867⟩,⟨⟨(R Z321 u8 8),Z4515,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1358,(R (R Z5260 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2247,(R (R Z6862 u64 64) u128 128),Z2247,Z2247⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z519,Z4671,Z519,Z519⟩,⟨(R u29 Z1567 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7417 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R Z776 u77 77),(R (R Z5004 u39 39) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1827,Z5619,Z1827,Z1827⟩,⟨(R u124 Z2665 124),Z7590,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4320,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1190,Z5159,Z1190,Z1190⟩,⟨Z2150,(R (R Z5831 u39 39) u103 103),Z2150,Z2150⟩,Z2946⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4552,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1411 91),Z5284,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2277,Z6952,Z2277,Z2277⟩,Z3320⟩,⟨⟨(R u91 Z555 91),Z4910,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5512,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2505 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩,⟨⟨Z928,Z5028,Z928,Z928⟩,⟨Z1853,(R (R Z5709 u39 39) u103 103),Z1853,Z1853⟩,⟨(R u62 Z2743 62),Z7733,(R u62 Z2743 62),(R u62 Z2743 62)⟩,(R (R Z4091 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4356,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1216 24),Z5186,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2183,(R (R Z6783 u16 16) u80 80),Z2183,Z2183⟩,Z3011⟩,⟨⟨Z471,Z4594,Z471,Z471⟩,⟨(R u124 Z1458 124),Z5425,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3430⟩,⟨⟨(R Z588 u16 16),Z4931,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1735,Z5545,Z1735,Z1735⟩,⟨Z2522,(R (R Z7470 u16 16) u80 80),Z2522,Z2522⟩,Z3787⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5060,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1927,Z5732,Z1927,Z1927⟩,⟨(R Z2782 u126 126),(R (R Z7765 u64 64) u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4188,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5104,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1976,Z5773,Z1976,Z1976⟩,⟨(R Z2838 u103 103),Z7819,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),Z4443,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1330,Z5231,Z1330,Z1330⟩,⟨Z2233,Z6839,Z2233,Z2233⟩,(R u124 Z3087 124)⟩,⟨⟨Z503,(R (R Z4632 u39 39) u103 103),Z503,Z503⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5463,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2398 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3589⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4973,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1814 u103 103),Z5601,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),Z7524,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4228,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,(R (R Z5140 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u72 Z2076 72),Z5806,(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u72 Z331 72),(R (R Z4521 u39 39) u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1391 91),Z5264,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2255,Z6869,Z2255,Z2255⟩,Z3211⟩,⟨⟨Z539,Z4679,Z539,Z539⟩,⟨(R u93 Z1581 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z2472,Z2472⟩,Z3677⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5008,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1831,(R (R Z5625 u39 39) u103 103),Z1831,Z1831⟩,⟨(R Z2677 u84 84),Z7613,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z4062⟩⟩,⟨⟨⟨Z139,Z4328,Z139,Z139⟩,⟨(R Z1197 u88 88),(R (R Z5165 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2157 u46 46),Z5849,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 Z2964 62)⟩,⟨⟨(R u1 Z408 1),Z4563,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1425,(R (R Z5288 u39 39) u103 103),Z1425,Z1425⟩,⟨Z2281,(R (R Z7026 u64 64) u128 128),Z2281,Z2281⟩,Z3331⟩,⟨⟨Z560,Z4915,Z560,Z560⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5517,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2509 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3756⟩,⟨⟨(R Z932 u84 84),(R (R Z5032 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1860,Z5716,Z1860,Z1860⟩,⟨(R u62 Z2751 62),(R (R Z7740 u64 64) u128 128),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4097⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4387,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1278 u27 27),Z5211,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2187,(R (R Z6787 u16 16) u80 80),Z2187,Z2187⟩,(R u124 Z3026 124)⟩,⟨⟨Z477,Z4599,Z477,Z477⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩,⟨⟨Z599,Z4952,Z599,Z599⟩,⟨Z1750,Z5555,Z1750,Z1750⟩,⟨(R u113 Z2549 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3821⟩,⟨⟨(R u20 Z998 20),(R (R Z5065 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1940,Z5738,Z1940,Z1940⟩,⟨(R Z2786 u126 126),Z7776,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32208 ok32208)
