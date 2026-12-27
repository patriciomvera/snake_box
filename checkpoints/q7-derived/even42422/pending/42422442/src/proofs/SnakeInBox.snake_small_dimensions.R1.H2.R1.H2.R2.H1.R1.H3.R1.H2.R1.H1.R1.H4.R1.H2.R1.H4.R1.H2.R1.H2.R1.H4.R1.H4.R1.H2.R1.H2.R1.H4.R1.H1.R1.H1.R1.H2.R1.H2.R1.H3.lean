import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s36050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 1638472) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 1130537658029604902) (lf 112713432342661) (lf 112713432342661)) (lf 1958119)) (node (node (lf 110510650499205) (lf 3457381) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709974640019669132) (lf 8855247895680004816936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 6789149491433807593480) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9298240007368016167116)) (node (node (lf 11745222791) (lf 7379409277394614468624) (lf 11745222791) (lf 11745222791)) (node (lf 99517816152213) (lf 7822239241346715402292) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 9076545771971115532324) (lf 14430134423) (lf 14430134423)) (lf 68727329300533)) (node (node (lf 1548429) (lf 95668786282536) (lf 1548429) (lf 1548429)) (node (lf 2056381) (lf 1130511268005314572) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 140753326932048) (lf 2089183) (lf 2089183)) (lf 141304358953151))) (node (node (node (lf 1409359877) (lf 3178809) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 138552827412566) (lf 3825541129) (lf 3825541129)) (node (lf 1761415) (lf 1130534361507938372) (lf 1761415) (lf 1761415)) (lf 132506789404841)) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 112161460944936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192721) (lf 1071931485487497224) (lf 62128917192721) (lf 62128917192721)) (lf 16175194347)) (node (node (lf 9731940489) (lf 8855211853688846254096) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796951) (lf 116561118134336) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509769) (lf 1153049058962374692) (lf 123709622509769) (lf 123709622509769)) (lf 1103514964915290292)) (node (node (lf 1843359) (lf 117659287601196) (lf 1843359) (lf 1843359)) (node (lf 16980123837) (lf 1130531059349127182) (lf 16980123837) (lf 16980123837)) (lf 942181) (lf 1157564759124345056))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 9297915704756752678942) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012101) (lf 140754334449752) (lf 15638012101) (lf 15638012101)) (lf 16040943819)) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 3020234769) (lf 9297942734051098345516) (lf 3020234769) (lf 3020234769)) (node (lf 64327403610133) (lf 140746884251660) (lf 64327403610133) (lf 64327403610133)) (lf 62129856946281)) (node (node (lf 14295408787) (lf 7822320286348798918672) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418967) (lf 9372081006510169096264) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 7969876246530466807864) (lf 1728715) (lf 1728715)) (lf 140204310192311)) (node (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 1130493676490096662) (lf 8523341871) (lf 8523341871)) (lf 7047258149) (lf 3375365))) (node (node (node (lf 11208351879) (lf 3293529) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 7527046293573482151976) (lf 3020201997) (lf 3020201997)) (node (lf 1925323) (lf 140754334679156) (lf 1925323) (lf 1925323)) (lf 139104396091627)) (node (node (lf 9961448974183116652550) (lf 98965710602256) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 100067235512366) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 9076861011850404134926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753663541484)) (node (node (lf 118208171532435) (lf 139647641436176) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405154423445291048) (lf 1130493675550572552) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810645) (lf 972885277557784644) (lf 1810645) (lf 1810645)) (lf 14020088513050138345532)) (node (node (lf 10847144907794660253702) (lf 1490998) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953575609) (lf 90168208523300) (lf 12953575609) (lf 12953575609)) (lf 16443547813) (lf 3244303)))) (node (node (node (node (lf 155655) (lf 3260711) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 117661435084876) (lf 3825541159) (lf 3825541159)) (node (lf 125908377247941) (lf 138001057972280) (lf 125908377247941) (lf 125908377247941)) (lf 1892519)) (node (node (lf 900799099506311300) (lf 3228009) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154436111) (lf 7896026211044618059816) (lf 3154436111) (lf 3154436111)) (node (lf 1663119) (lf 1153012773199069192) (lf 1663119) (lf 1663119)) (lf 9298226494919463764140)) (node (node (lf 9346855575561) (lf 9371657637358869921808) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 8707691955289546227748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13724904574675183108148)) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 1130533258238197772) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 8781713147352444665944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099733975230))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 139653010145376) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852101) (lf 138003205521488) (lf 48933703852101) (lf 48933703852101)) (lf 128108474212521)) (node (node (lf 42334217707533) (lf 3195253) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 117659019165736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461164236816) (lf 8781695088973470040072) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17114734831)) (node (node (lf 3422740499) (lf 7895990169053459496976) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258007) (lf 7822338331533634011208) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866687688) (lf 7969822193439333613606) (lf 123159866687688) (lf 123159866687688)) (lf 69826975260759)) (node (node (lf 1843345) (lf 139649520484396) (lf 1843345) (lf 1843345)) (node (lf 1548461) (lf 1130538755930636302) (lf 1548461) (lf 1548461)) (lf 1594336947366314084) (lf 1157564758318907584))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 7527046288075924013086) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 1130538761970434152) (lf 15638012041) (lf 15638012041)) (lf 68727060930667)) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583670289) (lf 7527172396562072010796) (lf 7583670289) (lf 7583670289)) (node (lf 134704738771155) (lf 738668409583337486) (lf 134704738771155) (lf 134704738771155)) (lf 7584211049)) (node (node (lf 14295670933) (lf 8855355968876922372112) (lf 14295670933) (lf 14295670933)) (node (lf 7010591510958326464662) (lf 131955086458956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1044936275599687736) (lf 1810525) (lf 1810525)) (lf 1144050111280234678)) (node (node (lf 99517413499013) (lf 116560312827956) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 137998776270870) (lf 12953575583) (lf 12953575583)) (lf 7852564549) (lf 3178761))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 6641611585233067819048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 7969624018563054534664) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639725)) (node (node (lf 87420906365067) (lf 112159850332176) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308920467) (lf 7822320302841473335342) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 9076861015148939018260) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986913395)) (node (node (lf 118209782210711) (lf 95668115193886) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974313) (lf 137997836746760) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826911) (lf 1153040265016705092) (lf 1826911) (lf 1826911)) (lf 141304224653533)) (node (node (lf 96218610196615) (lf 112163071557696) (lf 96218610196615) (lf 96218610196615)) (node (lf 17248559289) (lf 1130533259848810532) (lf 17248559289) (lf 17248559289)) (lf 7449944167) (lf 3162391)))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 139651667968076) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026932878649892996) (lf 1130534360702631992) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 62129453998121)) (node (node (lf 900812294115631236) (lf 3178861) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026049777679) (lf 7527172394363048755240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 8560117987306438590472) (lf 1958031) (lf 1958031)) (lf 69826572574823)) (node (node (lf 5435957263) (lf 7527028265980833103888) (lf 5435957263) (lf 5435957263)) (node (lf 134702322458773) (lf 8855337975369133785142) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 1062939679261327396) (lf 53332287332425) (lf 53332287332425)) (lf 134706483601589)) (node (node (lf 10671546511) (lf 138549740404776) (lf 10671546511) (lf 10671546511)) (node (lf 4362575925) (lf 140754333827084) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401323098192) (lf 1153056759033544792) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304359002337))) (node (node (node (lf 78582687194285503361908741) (lf 3375425) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 128105521160359) (lf 2064508) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166948361) (lf 138005084799056) (lf 48933166948361) (lf 48933166948361)) (lf 8855486620552901755048)) (node (node (lf 9887797121270329483268) (lf 3211639) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583686701) (lf 138549740404776) (lf 7583686701) (lf 7583686701)) (node (lf 14295916691) (lf 639588118269378572) (lf 14295916691) (lf 14295916691)) (lf 140203773485231)) (node (node (lf 12013723795) (lf 9371729694952907980816) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8855392028460266979400) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608356753915930) (lf 1071947978161913894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13798732086116386390070)) (node (node (lf 1351717) (lf 109962840309806) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 1130504671472320532) (lf 4362592311) (lf 4362592311)) (lf 1925351) (lf 3195139))) (node (node (node (lf 1543626759) (lf 3178833) (lf 1543626759) (lf 1543626759)) (node (lf 11611234443) (lf 100066161770526) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 1108015258624950299) (lf 128107668906121) (lf 128107668906121)) (lf 68727060930637)) (node (node (lf 13758734477) (lf 3408255) (lf 13758734477) (lf 13758734477)) (node (lf 7583834129) (lf 8855355984270085161004) (lf 7583834129) (lf 7583834129)) (node (lf 134705007239381) (lf 828740402130911246) (lf 134705007239381) (lf 134705007239381)) (lf 7584194641)) (node (node (lf 47830836371475) (lf 8855391997673941401616) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 9372026969911710318676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 140749837041720) (lf 8389369941) (lf 8389369941)) (lf 1024123)) (node (node (lf 1026915284316102788) (lf 138550545711156) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 17114325175) (lf 1130534358420930582) (lf 17114325175) (lf 17114325175)) (lf 15906709733) (lf 3293449))) (node (node (node (lf 9740205138888510980100) (lf 3473761) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 7527055300772736909352) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 6051207670890045292552) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823917)) (node (node (lf 9731956871) (lf 131951059927056) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 7822338317239982850094) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 8560027923010472411158) (lf 65426781003799) (lf 65426781003799)) (lf 16443662515)) (node (node (lf 963870386419851410) (lf 112160789856286) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717040857256) (lf 1130534357481406472) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523604055) (lf 1071975465952673872) (lf 8523604055) (lf 8523604055)) (lf 9445872513900345131196)) (node (node (lf 100617059360903) (lf 131954281152576) (lf 100617059360903) (lf 100617059360903)) (node (lf 55530505150469) (lf 140754334023716) (lf 55530505150469) (lf 55530505150469)) (lf 7449927719) (lf 3359007)))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 138552693194836) (lf 7046766629) (lf 7046766629)) (node (lf 1892553) (lf 138001863278660) (lf 1892553) (lf 1892553)) (lf 13282128667113555558440)) (node (node (lf 5033287691) (lf 3162479) (lf 5033287691) (lf 5033287691)) (node (lf 105015105872015) (lf 109962437656616) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395921) (lf 7969876220142187741192) (lf 53331750395921) (lf 53331750395921)) (lf 13503584177088541573166)) (node (node (lf 5435957257) (lf 7084324422609508073488) (lf 5435957257) (lf 5435957257)) (node (lf 9002839869819446395028) (lf 131953610063926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549291054346977352) (lf 140748494864420) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 134705544077493)) (node (node (lf 14966579343) (lf 100067101294636) (lf 14966579343) (lf 14966579343)) (node (lf 8389107765) (lf 1130504671069667342) (lf 8389107765) (lf 8389107765)) (node (lf 17248821465) (lf 9076897092324469669996) (lf 17248821465) (lf 17248821465)) (lf 141304358772929))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 6420223629252828135454) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 1130533263338471512) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939)) (node (node (lf 11610988683) (lf 3342711) (lf 11610988683) (lf 11610988683)) (node (lf 4362461201) (lf 7084333445201925619756) (lf 4362461201) (lf 4362461201)) (node (lf 1089988771796639890) (lf 1153022669072302092) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16040911023)) (node (node (lf 1220629) (lf 7379562399781945344016) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 131954818023496) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 1153040263003439142) (lf 2056413) (lf 2056413)) (lf 140204310421687)) (node (node (lf 10773348923201055662084) (lf 131953073193006) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4228309039) (lf 1130533258775068692) (lf 4228309039) (lf 4228309039)) (lf 1876069) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 6420241649148895789096) (lf 15771984011) (lf 15771984011)) (node (lf 1486246156249423882) (lf 1130537662861443182) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 68726792233005)) (node (node (lf 25840603750411) (lf 86871082516496) (lf 25840603750411) (lf 25840603750411)) (node (lf 11216124835160998084624) (lf 139649520484396) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 134705007206597) (lf 1071934784022380558) (lf 134705007206597) (lf 134705007206597)) (lf 141303419363561)) (node (node (lf 10256777044239291965458) (lf 9298122862643030704144) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 31339772813353) (lf 139654083887216) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 1153049060304551992) (lf 16980386013) (lf 16980386013)) (lf 2056435)) (node (node (lf 56628003282983) (lf 112162400469046) (lf 56628003282983) (lf 56628003282983)) (node (lf 9371810785588483047582) (lf 1130494776941264932) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16443613413) (lf 3244301))) (node (node (node (lf 9740205152083120300036) (lf 3162467) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 846771849111306380) (lf 9371729708147047514152) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 8560027915313891016712) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590605)) (node (node (lf 10671480971) (lf 6198817656675055681552) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864357) (lf 8855392014166615818286) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577667287) (lf 1153056754604359702) (lf 16577667287) (lf 16577667287)) (lf 9224480056519836713138)) (node (node (lf 253979) (lf 1294366) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 1130484879725854732) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 1071984262045827152) (lf 17114603743) (lf 17114603743)) (lf 2089087)) (node (node (lf 1035927981531660455) (lf 112163608428616) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11953940565910847266820) (lf 1130522264866586662) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16577798375) (lf 3195173))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 138551887888456) (lf 2751782949) (lf 2751782949)) (node (lf 125908377215173) (lf 1130538757541249062) (lf 125908377215173) (lf 125908377215173)) (lf 16040911015)) (node (node (lf 110512261111941) (lf 3424615) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763625100) (lf 98967321215016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 747672310303211528) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368016167084)) (node (node (lf 11745353871) (lf 7895918111459421437968) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573477) (lf 100067638165556) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577716439) (lf 1153012775078117412) (lf 16577716439) (lf 16577716439)) (lf 68727329169461)) (node (node (lf 1810573) (lf 98967321215016) (lf 1810573) (lf 1810573)) (node (lf 1564851) (lf 137998105182220) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 8707908156658962727000) (lf 1826975) (lf 1826975)) (lf 141304358887615))) (node (node (node (lf 2483101701) (lf 3211577) (lf 2483101701) (lf 2483101701)) (node (lf 7046897705) (lf 139652339056726) (lf 7046897705) (lf 7046897705)) (node (lf 1892487) (lf 1130537660042870852) (lf 1892487) (lf 1892487)) (lf 128108608430249)) (node (node (lf 13624500363) (lf 3309935) (lf 13624500363) (lf 13624500363)) (node (lf 1071952929991475342) (lf 9298077839840896450600) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716465226405969936) (lf 140746615816200) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 132507192090799)) (node (node (lf 79724123619464) (lf 94567664025616) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 8855401031261475225664) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493385) (lf 9076861023945032040484) (lf 123709622493385) (lf 123709622493385)) (lf 9298262528114529304756)) (node (node (lf 15100797073) (lf 131952938975276) (lf 15100797073) (lf 15100797073)) (node (lf 12685058221) (lf 1130533258372415502) (lf 12685058221) (lf 12685058221)) (lf 876647) (lf 1157564759124345024))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 9371702681051725103134) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490495625) (lf 1130533264412213352) (lf 13490495625) (lf 13490495625)) (lf 16040943787)) (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583670313) (lf 7527082324569524437036) (lf 7583670313) (lf 7583670313)) (node (lf 64327135043605) (lf 8707836057283482812428) (lf 64327135043605) (lf 64327135043605)) (lf 62129856946257)) (node (node (lf 117110136283283) (lf 8855337954478412857360) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 8855392030659290234956) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 8560172056890246201400) (lf 2056403) (lf 2056403)) (lf 135805189939383)) (node (node (lf 99517145063557) (lf 105565196386356) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 1130494776001740822) (lf 8523341855) (lf 8523341855)) (lf 7852630117) (lf 3416479))) (node (node (node (lf 1171591) (lf 3342681) (lf 1171591) (lf 1171591)) (node (lf 7315234853) (lf 7822194198753371848744) (lf 7315234853) (lf 7315234853)) (node (lf 1663115) (lf 140754334695542) (lf 1663115) (lf 1663115)) (lf 132507057873101)) (node (node (lf 9961448981879765196810) (lf 100065222246416) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308936883) (lf 8855301942174068244526) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 738671708118220820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753663541480)) (node (node (lf 118209782145171) (lf 9372080975723843518480) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405158271937331240) (lf 1130494775062216712) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16980353229) (lf 1044942872669454404) (lf 16980353229) (lf 16980353229)) (lf 141304224719085)) (node (node (lf 10847144912192706764806) (lf 138550679928886) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 17248559295) (lf 137999715794980) (lf 17248559295) (lf 17248559295)) (lf 15369543845) (lf 3326223)))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 2751782921) (lf 131955086458956) (lf 2751782921) (lf 2751782921)) (node (lf 117111747289221) (lf 1130522266074546232) (lf 117111747289221) (lf 117111747289221)) (lf 1908841)) (node (node (lf 7379454313395251101828) (lf 3260777) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449468967) (lf 100066832859176) (lf 7449468967) (lf 7449468967)) (node (lf 16040681615) (lf 7231952413996934955016) (lf 16040681615) (lf 16040681615)) (lf 9298240007367613317292)) (node (node (lf 1140973581) (lf 6346436645261274316816) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 116560312827956) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 882795692287361060) (lf 1777753) (lf 1777753)) (lf 13724936101521842143284)) (node (node (lf 10551960965571011592206) (lf 117659019165736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056371) (lf 1130534357749841932) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348696) (lf 9076861052532334362712) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099197104318))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 1966192) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 138004279394384) (lf 57729796874309) (lf 57729796874309)) (lf 132506789159081)) (node (node (lf 9887797105876965343236) (lf 3277173) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154485289) (lf 9298122875837170237480) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 1153049057083326472) (lf 5839167571) (lf 5839167571)) (lf 140203907735727)) (node (node (lf 10134659219) (lf 8855220860888101011472) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 8855355999663247949896) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866671304) (lf 8560118003799113007142) (lf 123159866671304) (lf 123159866671304)) (lf 69826975162455)) (node (node (lf 1843393) (lf 98967723868206) (lf 1843393) (lf 1843393)) (node (lf 16980091053) (lf 140754333843470) (lf 16980091053) (lf 16980091053)) (lf 1892581) (lf 1157563658807279808))) (node (node (node (lf 1006706695) (lf 3244363) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 94568603549726) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 140754334580840) (lf 128107668906181) (lf 128107668906181)) (lf 68726792478797)) (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (node (lf 4362412049) (lf 7822320301741961707564) (lf 4362412049) (lf 4362412049)) (node (lf 134704470319301) (lf 747675608838094862) (lf 134704470319301) (lf 134704470319301)) (lf 7584211025)) (node (node (lf 117110136283269) (lf 112159850332176) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 9298239989218691383372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 1062950674377605176) (lf 6510321749) (lf 6510321749)) (lf 1112522164304265398)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 1130522263792844822) (lf 17114341567) (lf 17114341567)) (lf 7852564517) (lf 3211529))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 6715398561528040243240) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 1152998479547695112) (lf 59928820162573) (lf 59928820162573)) (lf 130307900154029)) (node (node (lf 96216999387275) (lf 116557896908816) (lf 96216999387275) (lf 96216999387275)) (node (lf 1089971177462849682) (lf 8855337970971087274030) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761367) (lf 1153055654958497812) (lf 1761367) (lf 1761367)) (lf 7852679219)) (node (node (lf 118209782145159) (lf 98966650126366) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719529) (lf 1130522262853320712) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 9076861041537218084932) (lf 6510338135) (lf 6510338135)) (lf 141304224653501)) (node (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 1130534359360454692) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986815079) (lf 3211543)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 117661971955796) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276696404100) (lf 1130537659237564472) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 13282160193960349040712)) (node (node (lf 1138699) (lf 3195245) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 7822320299542938452008) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528078) (lf 8707691939896383438856) (lf 130856783528078) (lf 130856783528078)) (lf 69826572574767)) (node (node (lf 1140957193) (lf 8855193839290336739344) (lf 1140957193) (lf 1140957193)) (node (lf 6936804533563976614036) (lf 109963377180726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210438565960) (lf 1071946878650286116) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 139104664461525)) (node (node (lf 12819095703) (lf 139649252048936) (lf 12819095703) (lf 12819095703)) (node (lf 4362575917) (lf 1130485979371716622) (lf 4362575917) (lf 4362575917)) (node (lf 15101321433) (lf 8781713156148537688168) (lf 15101321433) (lf 15101321433)) (lf 141304359002305))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 2080894) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 138005219033168) (lf 57729259970569) (lf 57729259970569)) (lf 1049465172316979368)) (node (node (lf 9731940491) (lf 3252619) (lf 9731940491) (lf 9731940491)) (node (lf 4362461225) (lf 139649252048936) (lf 4362461225) (lf 4362461225)) (node (lf 16309215443) (lf 1152999579327774732) (lf 16309215443) (lf 16309215443)) (lf 16040943791)) (node (node (lf 14161207443) (lf 7379508356586416799760) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 116561655005256) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827037) (lf 140748629082150) (lf 1827037) (lf 1827037)) (lf 13798732086116386258998)) (node (node (lf 29140078338053) (lf 112161863598126) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 1130511268542185492) (lf 4362592303) (lf 4362592303)) (lf 1990887) (lf 3219847))) (node (node (node (lf 2617368583) (lf 3244369) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296242312) (lf 1108015258960576620) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 68727060930605)) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908652483279650832) (lf 112161729380396) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134704738771141) (lf 7969822180245194080270) (lf 134704738771141) (lf 134704738771141)) (lf 7584161873)) (node (node (lf 47830836371463) (lf 116557896908816) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653868811560468630) (lf 138552693194836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 8560262128882793775160) (lf 8389369933) (lf 8389369933)) (lf 1040507)) (node (node (lf 1026919682362613892) (lf 139650057355316) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12819226783) (lf 1130537656955863062) (lf 12819226783) (lf 12819226783)) (lf 16443580645) (lf 3326217))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812884133) (lf 7895990182247599030312) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 6789140484234552836104) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091597)) (node (node (lf 10671497359) (lf 1179664) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412517) (lf 8855355985369596788782) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 972859988790345750) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577880275)) (node (node (lf 963870385950048390) (lf 116558836432926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897448) (lf 1130537656016338952) (lf 105565532897448) (lf 105565532897448)) (node (lf 6376054815) (lf 1108004263508508752) (lf 6376054815) (lf 6376054815)) (lf 9445872513900345000124)) (node (node (lf 127005875364007) (lf 1572928) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115726917) (lf 1130504672680280102) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 7986798631) (lf 3408159)))) (node (node (node (node (lf 80273610948740) (lf 3326257) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833158153) (lf 139652204838996) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646727) (lf 1130522266879852612) (lf 1646727) (lf 1646727)) (lf 13282160193960348811304)) (node (node (lf 9597722763) (lf 3211631) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 9371846801737359360040) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418129) (lf 8560172030501967134728) (lf 62127843418129) (lf 62127843418129)) (lf 13503584177088541540398)) (node (node (lf 79724190736521) (lf 7379472327789397770256) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 8855337980866691924032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054346960968) (lf 8560262117887677497380) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 1135041812513980628)) (node (node (lf 999903581552427150) (lf 105564659515436) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389107757) (lf 1130511268139532302) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 1153056760375722092) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 141304224686305))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 7084306415907579953182) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745161) (lf 1130534362850115672) (lf 57730333745161) (lf 57730333745161)) (lf 16040960235)) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 7583834159) (lf 7379481350381815316524) (lf 7583834159) (lf 7583834159)) (node (lf 1744981) (lf 7969876222341210996748) (lf 1744981) (lf 1744981)) (lf 17114718383)) (node (node (lf 1243039678052057092) (lf 8855301925681393827856) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802102669463) (lf 9298239987019668127816) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 1153049059096592422) (lf 1827027) (lf 1827027)) (lf 135805995245751)) (node (node (lf 10773348927599102173188) (lf 1425454) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4228309023) (lf 1130534358286712852) (lf 4228309023) (lf 4228309023)) (lf 7315726437) (lf 3318163))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981860438154) (lf 6641602578033813061672) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679563) (lf 1130538762373087342) (lf 1679563) (lf 1679563)) (lf 110016824881924623630630988)) (node (node (lf 25840603750407) (lf 92368640737296) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 7084369475098456277038) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 140747018469390) (lf 121510330671253) (lf 121510330671253)) (lf 141303419347177)) (node (node (lf 10256777044238822162438) (lf 123154966773776) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558569) (lf 1130480481410842632) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843421) (lf 9076861034940148318264) (lf 1843421) (lf 1843421)) (lf 2056427)) (node (node (lf 30239724199943) (lf 116560447045686) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581121) (lf 1130504672546062372) (lf 1581121) (lf 1581121)) (lf 15906676933) (lf 3326221))) (node (node (node (lf 92918464454791) (lf 3195235) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674276) (lf 6715425583125804515368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 8707601867903835865096) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104127590573)) (node (node (lf 11745222795) (lf 6346391609265000529936) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 117659421818926) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384919) (lf 747687703466000420) (lf 14564384919) (lf 14564384919)) (lf 2007157)) (node (node (lf 1220749) (lf 138549069316126) (lf 1220749) (lf 1220749)) (node (lf 1564861) (lf 1130493675819008012) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 140753058463824) (lf 1827031) (lf 1827031)) (lf 14093884496544902398014)) (node (node (lf 1035923583082487942) (lf 117661166649416) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11953940565911115702276) (lf 1130531060959739942) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1908967) (lf 3227941))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 139651399532616) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 140754334040102) (lf 117111478853765) (lf 117111478853765)) (lf 2023655)) (node (node (lf 110512261177481) (lf 3178857) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 9297969753449839362088) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 7969741112153366380552) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8855504637150434525356)) (node (node (lf 6420178585566483398790) (lf 86871082516496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573461) (lf 109963242962996) (lf 134702322573461) (lf 134702322573461)) (node (lf 14967038103) (lf 828752496758816804) (lf 14967038103) (lf 14967038103)) (lf 13724936101522781798484)) (node (node (lf 12684796045) (lf 100066832859176) (lf 12684796045) (lf 12684796045)) (node (lf 1564843) (lf 1130522263121756172) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 8781695132953935151192) (lf 17114587295) (lf 17114587295)) (lf 9445881521099734106334))) (node (node (node (lf 4630585349) (lf 3277113) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 131956428636256) (lf 7046766601) (lf 7046766601)) (node (lf 126458200129670) (lf 1130538759554515012) (lf 126458200129670) (lf 126458200129670)) (lf 132506789388489)) (node (node (lf 909820592747806859) (lf 3342703) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1071961176664260750) (lf 116559507521576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078755344) (lf 8560262102494514708488) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16175194343)) (node (node (lf 1204243) (lf 6715398548333900709904) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 117660629778496) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687700) (lf 1153056755543883812) (lf 123159866687700) (lf 123159866687700)) (lf 1135041811574325428)) (node (node (lf 15101075615) (lf 1409068) (lf 15101075615) (lf 15101075615)) (node (lf 1548469) (lf 1130534357884059662) (lf 1548469) (lf 1548469)) (lf 942183) (lf 1157564759124213952))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 6420241643651337650206) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638143177) (lf 1130534363923857512) (lf 15638143177) (lf 15638143177)) (lf 9224444023324234301610)) (node (node (lf 11611021453) (lf 3416479) (lf 11611021453) (lf 11611021453)) (node (lf 4362444817) (lf 98967589650476) (lf 4362444817) (lf 4362444817)) (node (lf 102762089264516544363790356) (lf 1153040261258608652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7584211053)) (node (node (lf 12147925125) (lf 109960827043856) (lf 12147925125) (lf 12147925125)) (node (lf 135802505322663) (lf 116561923440716) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 1153029269094957112) (lf 2056395) (lf 2056395)) (lf 1144050111280365782)) (node (node (lf 125906229469349) (lf 109963242962996) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 1130504671606538262) (lf 12953575607) (lf 12953575607)) (lf 7315693637) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 8855211866882985787432) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 5239505895649074839560) (lf 1679437) (lf 1679437)) (lf 132507057873069)) (node (node (lf 9961448981879765196806) (lf 105562780467216) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12282388627) (lf 9371810776238875213870) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 140747421122580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753663525096)) (node (node (lf 100615985488007) (lf 92369580261406) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405158271937314856) (lf 1130504670667014152) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1810637) (lf 8560262135479863541828) (lf 1810637) (lf 1810637)) (lf 141304224719069)) (node (node (lf 10847144912193109417990) (lf 139650191573046) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953559225) (lf 1130522264732368932) (lf 12953559225) (lf 12953559225)) (lf 9003074085041038983332) (lf 3195157)))) (node (node (node (node (lf 1161938600137375748) (lf 3326247) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046766631) (lf 1671244) (lf 7046766631) (lf 7046766631)) (node (lf 1026937276964864197) (lf 1130531062167699512) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 62129454227529)) (node (node (lf 900812293645844612) (lf 3309929) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 9297978760649094119464) (lf 7449468943) (lf 7449468943)) (node (lf 1958111) (lf 828737103596027912) (lf 1958111) (lf 1958111)) (lf 1957999)) (node (node (lf 1140973577) (lf 7084306408210998558736) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025301) (lf 105565330604086) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 972867685371740196) (lf 53332287348821) (lf 53332287348821)) (lf 139104664576213)) (node (node (lf 10551960982613777399830) (lf 131952670539816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056363) (lf 1130537656284774412) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 1153052360986968152) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9408965512754617893054))) (node (node (node (lf 4630683653) (lf 3522875) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 138554572243056) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 138004547862608) (lf 44535120437257) (lf 44535120437257)) (lf 1080992019110461640)) (node (node (lf 81000834017446539126980612) (lf 3309941) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362461229) (lf 123156577386536) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 9076861008551869251592) (lf 14430150867) (lf 14430150867)) (lf 16175194287)) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 112163608428616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 972868784883367974) (lf 778333) (lf 778333)) (lf 69826975031351)) (node (node (lf 15101075601) (lf 100067235512366) (lf 15101075601) (lf 15101075601)) (node (lf 2072765) (lf 1130493676355878932) (lf 2072765) (lf 2072765)) (lf 1925349) (lf 3162371))) (node (node (node (lf 1543577607) (lf 3342667) (lf 1543577607) (lf 1543577607)) (node (lf 10994736874783114616842) (lf 7084333437505344225310) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 119310502109321) (lf 1130534364192292972) (lf 119310502109321) (lf 119310502109321)) (lf 68726792478765)) (node (node (lf 13758472325) (lf 3359103) (lf 13758472325) (lf 13758472325)) (node (lf 7583834153) (lf 8855337969871575646252) (lf 7583834153) (lf 7583834153)) (node (lf 117112149942421) (lf 7969741115451901263886) (lf 117112149942421) (lf 117112149942421)) (lf 62129722695761)) (node (node (lf 954862087049461892) (lf 9298077826646756917264) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 131955623329876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 1071957873766563896) (lf 6510321741) (lf 6510321741)) (lf 1144050110474928310)) (node (node (lf 125905692565637) (lf 131953475846196) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 1130531059885998102) (lf 12819292335) (lf 12819292335)) (lf 6778560549) (lf 3227913))) (node (node (node (lf 22541129293831) (lf 3375457) (lf 22541129293831) (lf 22541129293831)) (node (lf 130303739125925) (lf 7084333443002902364200) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 639585919246123016) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091621)) (node (node (lf 9731956875) (lf 117657408552976) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 109962840309806) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 6125057705276382412822) (lf 48934106587159) (lf 48934106587159)) (lf 16577896691)) (node (node (lf 819742003734659206) (lf 100066161770526) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288703145) (lf 1130531058946473992) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523620447) (lf 1044953867785797712) (lf 8523620447) (lf 8523620447)) (lf 139104664527037)) (node (node (lf 100616656707719) (lf 117660629778496) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 1130537657895387172) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3277079)))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 131955623329876) (lf 3825541157) (lf 3825541157)) (node (lf 1026937276964839556) (lf 1130538758749208632) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13282160193960349040680)) (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 7896107275837910876200) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 1153022668803866632) (lf 53331750395977) (lf 53331750395977)) (lf 13503584177088541573222)) (node (node (lf 44531361882121) (lf 92368640737296) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759972) (lf 9298059833138968330294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054346977364) (lf 1098968476817162276) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 139104664461493)) (node (node (lf 14966579351) (lf 95669054717996) (lf 14966579351) (lf 14966579351)) (node (lf 8389140541) (lf 1130493675953225742) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 9076861061328427384936) (lf 141302345474265) (lf 141302345474265)) (lf 141304358904033))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 139654889193596) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333810761) (lf 17181925456) (lf 57730333810761) (lf 57730333810761)) (lf 1080992019110232232)) (node (node (lf 95117487743115) (lf 3277175) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154452497) (lf 9372080988917983051816) (lf 3154452497) (lf 3154452497)) (node (lf 14430134419) (lf 738667310071709708) (lf 14430134419) (lf 14430134419)) (lf 17114718439)) (node (node (lf 14161436819) (lf 98965710602256) (lf 14161436819) (lf 14161436819)) (node (lf 135802505339063) (lf 117661166649416) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 8560262118987189125158) (lf 1810643) (lf 1810643)) (lf 13798700558169410289718)) (node (node (lf 55528894275589) (lf 116559910174766) (lf 55528894275589) (lf 55528894275589)) (node (lf 4362592287) (lf 137998642053140) (lf 4362592287) (lf 4362592287)) (lf 1990891) (lf 3227907))) (node (node (node (lf 2617434119) (lf 3260753) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 9298059819944828796958) (lf 11745452171) (lf 11745452171)) (node (lf 7181279307) (lf 1130538762238869612) (lf 7181279307) (lf 7181279307)) (lf 62129722466349)) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 11216124825265393434640) (lf 9298113870836938735660) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 119311307415701) (lf 972855590743834638) (lf 119311307415701) (lf 119311307415701)) (lf 132507192107241)) (node (node (lf 47832447049751) (lf 9298113855443775946768) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 9372081013107238862932) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 8781623057767711047736) (lf 15101305045) (lf 15101305045)) (lf 2072827)) (node (node (lf 1026919682631049348) (lf 105565330604086) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325167) (lf 1130538756467507222) (lf 17114325167) (lf 17114325167)) (lf 15638241477) (lf 3178765))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 8855220874082240544808) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 738665111048454152) (lf 130306960629957) (lf 130306960629957)) (lf 139104396091565)) (node (node (lf 11745239183) (lf 138548129792016) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 112161863598126) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384979) (lf 1153040261929697302) (lf 14564384979) (lf 14564384979)) (lf 16577880243)) (node (node (lf 963870386419851398) (lf 117658348077086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532881064) (lf 1130538755527983112) (lf 105565532881064) (lf 105565532881064)) (node (lf 8523603999) (lf 140751984590928) (lf 8523603999) (lf 8523603999)) (lf 9445872513899808129212)) (node (node (lf 127005338427527) (lf 138551351017536) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953868503918762827780) (lf 1130511269750145062) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 13208400242012188368934) (lf 3490079)))) (node (node (node (node (lf 1089541) (lf 3195187) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 131955757547606) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503909065) (lf 1130531062973005892) (lf 15503909065) (lf 15503909065)) (lf 13282160193960214593576)) (node (node (lf 11476770955) (lf 3244399) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 7822338313941447966760) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 972852292208951304) (lf 62128917192777) (lf 62128917192777)) (lf 13503584176538450182190)) (node (node (lf 9731956877) (lf 7527046280379342618640) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 109964048269376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 1153040262869221412) (lf 123709622509781) (lf 123709622509781)) (lf 1135041812513980596)) (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (node (lf 12953559221) (lf 137998239399950) (lf 12953559221) (lf 12953559221)) (lf 843877) (lf 141304224686273))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 7527028273677414498334) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12101532535098593321028) (lf 1130537661385048152) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 15906726091)) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583686673) (lf 8855220876281263800364) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610181) (lf 972854491232206860) (lf 64327403610181) (lf 64327403610181)) (lf 9372026984762366017710)) (node (node (lf 10182981059645083369476) (lf 105562780467216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 138551887888456) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 9076861025044543668262) (lf 1827019) (lf 1827019)) (lf 140204310323415)) (node (node (lf 99517413531813) (lf 138550143057966) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 1130537656821645332) (lf 8523341879) (lf 8523341879)) (lf 7852597349) (lf 3326211))) (node (node (node (lf 1122439) (lf 3211609) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 7084324435803647606824) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 140754334629998) (lf 15772262603) (lf 15772262603)) (lf 110016824881924623630630956)) (node (node (lf 81604190059559036492267526) (lf 94567664025616) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11289920813158069854226) (lf 7379517380278345973806) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134704470204565) (lf 8781623034677966864398) (lf 134704470204565) (lf 134704470204565)) (lf 1153054011731837160)) (node (node (lf 10256777044239291965446) (lf 131951059927056) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953542185) (lf 1130481580922486792) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832804045) (lf 1153052358839484472) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675347548)) (node (node (lf 10846928735012546469894) (lf 117659958689846) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362592313) (lf 1130511269615927332) (lf 4362592313) (lf 4362592313)) (lf 15906676901) (lf 3162383))) (node (node (node (lf 110510650499207) (lf 3228003) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 7379508369780556333096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990904631520952460) (lf 9076536749378697986056) (lf 990904631520952460) (lf 990904631520952460)) (lf 130307497500845)) (node (node (lf 96217938911367) (lf 6420178585559972954128) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 131953073193006) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 7969741127546529169444) (lf 135804250415255) (lf 135804250415255)) (lf 68727329415253)) (node (node (lf 1548437) (lf 139648580960286) (lf 1548437) (lf 1548437)) (node (lf 1548467) (lf 1130494775330652172) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 1071986461069115472) (lf 17114587351) (lf 17114587351)) (lf 14093884496544365527102)) (node (node (lf 1035927981128999046) (lf 123158724870216) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117111747322053) (lf 1130533259983028262) (lf 117111747322053) (lf 117111747322053)) (lf 15638257831) (lf 3260709))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 116561923440716) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907571875973) (lf 1130511270958104632) (lf 125907571875973) (lf 125907571875973)) (lf 16577781927)) (node (node (lf 756683911430455428) (lf 3211625) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154468879) (lf 7379517376979811090472) (lf 3154468879) (lf 3154468879)) (node (lf 1958091) (lf 8560036922513145774088) (lf 1958091) (lf 1958091)) (lf 9298240007368015970476)) (node (node (lf 1187857) (lf 9297870661063897497616) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 8855355988668131672116) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650839) (lf 8560118002699601379364) (lf 16577650839) (lf 16577650839)) (lf 13724936101522781667380)) (node (node (lf 120958896734348) (lf 105564391079976) (lf 120958896734348) (lf 120958896734348)) (node (lf 2056383) (lf 1130531059214909452) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1153049062452035672) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302))) (node (node (node (lf 2483134469) (lf 3309881) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 1835104) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 140754334285892) (lf 1646665) (lf 1646665)) (lf 132506789388457)) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 9298113868637915480104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078722576) (lf 1153040260990173192) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 132507192058031)) (node (node (lf 1543675923) (lf 7084333429808762830864) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 131954281152576) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311374647496) (lf 828753596270444582) (lf 119311374647496) (lf 119311374647496)) (lf 2023543)) (node (node (lf 1581201) (lf 138550008840236) (lf 1581201) (lf 1581201)) (node (lf 16980091061) (lf 1130537656418992142) (lf 16980091061) (lf 16980091061)) (lf 942187) (lf 9482770506746634698944))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 7084324430306089467934) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564270217) (lf 1130537662458789992) (lf 14564270217) (lf 14564270217)) (lf 1941613)) (node (node (lf 13758505101) (lf 3473789) (lf 13758505101) (lf 13758505101)) (node (lf 7583834157) (lf 100067101294636) (lf 7583834157) (lf 7583834157)) (node (lf 119311307530437) (lf 9076861010750892507148) (lf 119311307530437) (lf 119311307530437)) (lf 62129856913489)) (node (node (lf 14295408773) (lf 9371846788543219826704) (lf 14295408773) (lf 14295408773)) (node (lf 135801968320663) (lf 9298113888429124780108) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967398977738) (lf 972878680488017976) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 1144050111280365750)) (node (node (lf 125905424130181) (lf 112162266251316) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575599) (lf 1130511268676403222) (lf 12953575599) (lf 12953575599)) (lf 7315693605) (lf 3383707))) (node (node (node (lf 1237127) (lf 3391835) (lf 1237127) (lf 1237127)) (node (lf 59926403915789) (lf 94569274638376) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 630578719991365640) (lf 59928820162629) (lf 59928820162629)) (lf 139104127639757)) (node (node (lf 9961448981879698046982) (lf 109960827043856) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 7527172397661583638574) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 1153040261795479572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1990771)) (node (node (lf 118208171532423) (lf 94568603549726) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 1130511267736879112) (lf 106115288719541) (lf 106115288719541)) (node (lf 2072797) (lf 8707836088069808390212) (lf 2072797) (lf 2072797)) (lf 141304224719037)) (node (node (lf 100617059377319) (lf 109964048269376) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559293) (lf 1130531060825522212) (lf 17248559293) (lf 17248559293)) (lf 1892455) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 138552156323916) (lf 31338833174537) (lf 31338833174537)) (node (lf 954875284611965060) (lf 1130533261190987832) (lf 954875284611965060) (lf 954875284611965060)) (lf 57731139051561)) (node (node (lf 900812294115631238) (lf 3342697) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 25841409253391) (lf 8855301938875533361192) (lf 25841409253391) (lf 25841409253391)) (node (lf 1826959) (lf 7969822176946659196936) (lf 1826959) (lf 1826959)) (lf 69826572574827)) (node (node (lf 44531361898505) (lf 7379454313390888255504) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 7896107283534492270646) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 1044925280483409956) (lf 53332287348809) (lf 53332287348809)) (lf 139104664576181)) (node (node (lf 10551960982613777399822) (lf 1376296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004373065187498) (lf 1130538755796418572) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457315920) (lf 1153055659521900632) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304359002353))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 139654083887216) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745221) (lf 138004682096720) (lf 57730333745221) (lf 57730333745221)) (lf 1080992019110461608)) (node (node (lf 9887797121270329483274) (lf 3162487) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3154485265) (lf 131952670539816) (lf 3154485265) (lf 3154485265)) (node (lf 16309199059) (lf 1153056753664835592) (lf 16309199059) (lf 16309199059)) (lf 17114718443)) (node (node (lf 14161191059) (lf 9297942718657935556624) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 9371864833728054919240) (lf 101717107957927) (lf 101717107957927)) (node (lf 778315) (lf 1044926379995037734) (lf 778315) (lf 778315)) (lf 13798732086116386390102)) (node (node (lf 123158188507280) (lf 105564793733166) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 1130494775867523092) (lf 1564735) (lf 1564735)) (lf 1990885) (lf 3187075))) (node (node (node (lf 2617319431) (lf 3457357) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 9297942726354516951070) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 1130537662727225452) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930661)) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583637521) (lf 109962706092076) (lf 7583637521) (lf 7583637521)) (node (lf 121510599237829) (lf 1153012773601722382) (lf 121510599237829) (lf 121510599237829)) (lf 7584194665)) (node (node (lf 1237015) (lf 9371864802941729341456) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9298239993616737894484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 1098979471933440056) (lf 8389402717) (lf 8389402717)) (lf 9372058511608756486326)) (node (node (lf 810742502202318980) (lf 1474612) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819292319) (lf 1130533258909286422) (lf 12819292319) (lf 12819292319)) (lf 107598678076773038304034852) (lf 3260681))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 7379481348182792060968) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 1152999579059339272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057823949)) (node (node (lf 96216999387271) (lf 123154966773776) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638579237) (lf 9298059828740921819182) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254295) (lf 738672807629848598) (lf 65426915254295) (lf 65426915254295)) (lf 16443662547)) (node (node (lf 963857191810515078) (lf 105563719991326) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565532897460) (lf 1130533257969762312) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338079) (lf 1062968266563715152) (lf 6510338079) (lf 6510338079)) (lf 9445872513900345131228)) (node (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 1130538757407031332) (lf 46734412161093) (lf 46734412161093)) (lf 7986864231) (lf 3326231)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 1736788) (lf 2751766537) (lf 2751766537)) (node (lf 1761481) (lf 140754334187576) (lf 1761481) (lf 1761481)) (lf 108807456308923179341512744)) (node (node (lf 2885804043) (lf 3309933) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 8855337967672552390696) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192781) (lf 882780299124572168) (lf 62128917192781) (lf 62128917192781)) (lf 13503521126143666995246)) (node (node (lf 5435957261) (lf 6420241635954756255760) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 117659958689846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549287205854937160) (lf 1107975676206120996) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 139104664330421)) (node (node (lf 12819095695) (lf 98967589650476) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 1130494775464869902) (lf 4094074925) (lf 4094074925)) (node (lf 15101305049) (lf 9076870070726705397868) (lf 15101305049) (lf 15101305049)) (lf 141304358904001))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 6346436652957855711262) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852041) (lf 1130531064315183192) (lf 48933703852041) (lf 48933703852041)) (lf 1080992018976014504)) (node (node (lf 112709673787531) (lf 3309943) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583686697) (lf 6715398563727063498796) (lf 7583686697) (lf 7583686697)) (node (lf 16309182611) (lf 7969822179145682452492) (lf 16309182611) (lf 16309182611)) (lf 140203773452463)) (node (node (lf 945853788350218387) (lf 9297978747454954586128) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107859607) (lf 9298122893429356281928) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 8781623047872106397734) (lf 1810635) (lf 1810635)) (lf 140204310421719)) (node (node (lf 10773132750418941878276) (lf 117659421818926) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8523358271) (lf 1130531059751780372) (lf 8523358271) (lf 8523358271)) (lf 133056612319460) (lf 3285391))) (node (node (node (lf 9597689991) (lf 3342673) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 9371909846634584522782) (lf 15772016811) (lf 15772016811)) (node (lf 5167996939) (lf 140754334613612) (lf 5167996939) (lf 5167996939)) (lf 68726792429613)) (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 11216124835161132302352) (lf 131952938975276) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 134704738771093) (lf 1044913185855504398) (lf 134704738771093) (lf 134704738771093)) (lf 141303419363565)) (node (node (lf 10256632915856606773254) (lf 117657408552976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 131956428636256) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 1153040264211398712) (lf 15101305037) (lf 15101305037)) (lf 2089211)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 140754333909014) (lf 17114325151) (lf 17114325151)) (lf 15638241445) (lf 3195149))) (node (node (node (lf 9740205152083120300038) (lf 3539297) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304812884109) (lf 95668786282536) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793800333) (lf 7969732104954111623176) (lf 121509793800333) (lf 121509793800333)) (lf 132507057627309)) (node (node (lf 96217938911371) (lf 139647641436176) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 9298077843139431333934) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967054551) (lf 9076861016248450646038) (lf 14967054551) (lf 14967054551)) (lf 16309182643)) (node (node (lf 7896026205551422750854) (lf 131951999451166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 140754333794312) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 1062977062656868432) (lf 1843423) (lf 1843423)) (lf 9335178535360133824700)) (node (node (lf 819750800968704134) (lf 139650862661696) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11953940561512800755716) (lf 137999850012710) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040927463) (lf 3178789)))) (node (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1753174) (lf 57727112224777) (lf 57727112224777)) (node (lf 1892567) (lf 1130533261996294212) (lf 1892567) (lf 1892567)) (lf 132506789404873)) (node (node (lf 11476787339) (lf 3260783) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 8855355982071061905448) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750363153) (lf 1044909887320621064) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735787)) (node (node (lf 9731956873) (lf 7822194185559232315408) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 7896161332227578953792) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 8707908128071660404772) (lf 119311441764553) (lf 119311441764553)) (lf 1135041812513849524)) (node (node (lf 1581215) (lf 112161729380396) (lf 1581215) (lf 1581215)) (node (lf 12953559213) (lf 1130522263255973902) (lf 12953559213) (lf 12953559213)) (lf 876645) (lf 141303419248833))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 92369580261406) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564270277) (lf 1130538760896692312) (lf 14564270277) (lf 14564270277)) (lf 15906726059)) (node (node (lf 9731940485) (lf 3219847) (lf 9731940485) (lf 9731940485)) (node (lf 4362444841) (lf 95669054717996) (lf 4362444841) (lf 4362444841)) (node (lf 48933972254741) (lf 1044912086343876620) (lf 48933972254741) (lf 48933972254741)) (lf 1974385)) (node (node (lf 12147925139) (lf 7527172381168909221904) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 139651399532616) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 882806687403638840) (lf 2056415) (lf 2056415)) (lf 140204310323383)) (node (node (lf 95119098552453) (lf 139649654702126) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 140754333892628) (lf 4228243487) (lf 4228243487)) (lf 7047258181) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3277145) (lf 10134610055) (lf 10134610055)) (node (lf 4094009381) (lf 7379472340983537303592) (lf 4094009381) (lf 4094009381)) (node (lf 13758980235) (lf 1130538762775740532) (lf 13758980235) (lf 13758980235)) (lf 110016382146554406048989228)) (node (node (lf 9961376916589078724614) (lf 95667175669776) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282405043) (lf 7527091332868290822190) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 1153040261392826382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507124990184)) (node (node (lf 100615985488019) (lf 9298239956233342550032) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710617616424) (lf 1130485978969063432) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16980353237) (lf 1153056756886061112) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675216444)) (node (node (lf 10847144912193109426215) (lf 131953610063926) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1441187619047702584) (lf 90165322481691) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547845) (lf 3211535))) (node (node (node (lf 110512261111943) (lf 3342691) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877763674252) (lf 7822230227550390878248) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062962225558880396) (lf 1153011673687425032) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104127393965)) (node (node (lf 10671480967) (lf 6715326490739862650896) (lf 10671480967) (lf 10671480967)) (node (lf 101716973740197) (lf 139649654702126) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650899) (lf 8560036937906308562980) (lf 16577650899) (lf 16577650899)) (lf 68727329415221)) (node (node (lf 1810581) (lf 94569274638376) (lf 1810581) (lf 1810581)) (node (lf 1548459) (lf 1130504670935449612) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 1108015258624950352) (lf 14967038111) (lf 14967038111)) (lf 141304358953199)) (node (node (lf 1035927981531652230) (lf 131954818023496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840344261) (lf 1130534359494672422) (lf 125907840344261) (lf 125907840344261)) (lf 16577847527) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p36050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d1612189889e87049c6714f418b6a1af279fc5bb0c313cf645286969e77168c79cc28b03c13cde3b186831e6b16d438d4f3385ae0b4c362825d1a2234643b186830d0e16d4232871b09760fd2798c5c9097a0fe2797c4bd1a293cb63bf8d189d0b110c7424f2b85da1c82794c6ed0bbe16da793c4911a253c9625f83f89e47134468c85951e4314ac20b85249e3f049c0bf8ce29e3b177c2698e869e1722bc78c8d151e16109c21d84331a1a342c2698dac9e1722bc3f485eb1e161cd42d08619111a21ac3e8804d02b6001403a4f1b804a01d2785c04d0bd613ac2778d0d00d21824212843f1e1e342c44680251e153c662f586e90b7a1cd427584ef1a1a01a43048425084e10fc78784471a16221c4468c75117e21ac0268025107e1f441fc80730986044c78bcce31e2b05ec65a4f1386563b92788c82f111e1852787c427087e18642df8d0a9e1b008c00f8cb49e1701d4784c86b0fa13c1e02c808c86a3181402e8424869f0d3c1c183509e0b00cc08d8eba9e07174c3194f0180a202540064eff80ba180427b84249dfb1c6c171868a9df700dc77cc05d011903ce0b98171002603cc0444ef7864a08440f18e8f0c353bd64038ef391661f82778c4fb08493bbe009800f02d93bb6007816e9dd7083c774c1e11dcf3a6c03a4ee58bda01540f14ee3824e0c8c0f1815b063b202445087ec86330c741be83189ba301a46e84ddf8b021aa43c2417587aa377a0b8c175002e05c2392c35d139d1c7e01e81ce8d171c942d7871e8d0f1a2c2d686869dc3155c2424edf8bc6075276ec4cd0a8d3b6e2ef871c9db3057c098831b06dd3b5e16489669dab0f3c1e981fe9da7178c0ea813f0292006c05d84149da30f341a44ecf825605ba766c5ab0b5a1af2765c5db08f21a2a764c4b70a8d3b1e417888e9d8b176c6e24ec3804e099c0dc4ec18256053275fc149062d3af604d81049d77026c0694eb982563ade04d801a9d6b1d5c3aa87a48e9b1bb439047498e9216cc3a64eb38c0e07fa758c3c71bcd20ee2aa8557082920b61bc883b1059207e45d881e9d5f17fc3bf87469d5b0db43924eab895e1be2454c8bf11513aa6128801a9d4f0c940f14ea58086138a751c7fd115722844554ea185be0e3a74fc6030b6d3a760f18e9b90721f2274cc22f0c06016c0fd47f980e61fe474bc8bf0f953a5644488179166205a749c6171d230784747c83911093a3645e88129d1722f43e44e89849e0a7a5decc1305ee2ef2743c44d1d0b00e42094e838b6e1d6437985469d03010c20948c38bee18ba3e1c8c30f8621bc2c54e7f8a9e1d7273ec325150d39ee02c80889cf3088446d475d8ea21d7273ac7591ce939de2df842b07ed1f663ec87fa9ceb1bbc2a34e7385ee1704738c02b037539be2df842f0c3139b61b08803117a2082735c24f013e0412734c7170ee5399e2c283d70f1539962ae83fd08f9398e3ab857d0e821e22730c7130e1a16da72fc39b0cb21d8272ec87310ea20da72dc63b012139661e5878a8eeb158c3ba40918eaa1dcc3ba86ed0bb216da047c091001e023a72bc043081d395600687b38f661ec2729c58d0efa3946466886c9c9f0f543c64e4d8baa1032725c337046207f2724c6c90bd2186a723c5c10371391626b85249c870d3428482df095a0532720c4f9084938fe26584d90a8d1ede04f829302091ebe41088250f5e1edc457888b1c7b1cd42d086188ab7151c2ad81ae9c1300047044e3b85ce0e3a71cc55d090138de16f834a9c5f064471781049c6b010c0a64e33808613740a648239c1e208a718c2fb1a2938be00c816e9c5b0e9c1d581d49c5704ac0b9478d8eae1e32714c8a11049389e022801a9c4b12b42a34e238976145a710c5db08ea103270fc5db08ea105270ec55d0a8d386e1278278915b22fc3f24899917a22623ddc7bb115938665d285469c2f383c4434e158bc601142084e1390d62112708c19102da00640824e0f917e1fe2706c6ed0e952006096838e8f7f1efc4004e0b897e381e00085bf0bd2381a704c5bf1c0f1864702cdc707f1380e450885e9c030bec5854dff8a8e0e040c34ded8aae378a3f8cded0fe137f634682a49bf70a4c1c747c78fe21f1c6fcc86d0b1937de3ab81ff0c06181c3c64df5826205b26f9c12b02d937c635d8def82060a926f6c8cf10d937ae0a38141003537a60818de7849e0a926f2c55d09c1378e22d847c9bc3373c2c64ddf8eae160435d878a9bbb18240ff4ddb90821f6645987d8912b22cc44a4dd98dda1c6a6ebc55708f937563aa87749ba722fc41f4dd18c1207f2408c8c51021373e6d2886e90b7216c46788c09b9b211443587fe9b970e7c6de47878eae1e1a6e4c0010b7e0fdc30c8dc7907e22fc4434dc58c761a0a6e1c24f05413706127867d038209ea31bc5ab0e8d18d631a85ab0c6d36fe46688c085530d4c1c482a89b7b093c13f4db39b66250c1628acc9b771d541d5867f0eed36c66d883de9b7306f41d1827889e712ac2794db785be36d612783a3071d36ce16382d1123536c66d288329b5f174c3164dad8bbe104a6d5c7f7107322f440147c58f8a20e243cc7af10f216a26d4c3d5078e1e8a6d3c12b0035369646288c29b4720c46d0c8cf0fe1367e46a87f590ea1fd2466c8cf119936761d1827a8b23233446788308b1f05e42b783b5031914b62c8852d0b1d) (ReplayFast.packedGroup 6 0x1cc46868e41022632d40868cc9020e2f8c6d48d0b1e6620fc45f87cb1f5a33bc7d8c04d00e93eb61a385071f5936a66d48faa9c83044c7208cb49f5f11dc23985469f2f17547cb48a3822632d44518e4180423902760c4ff0a8d228e3988d0d114633ec0278d111ede3b0403a4fad832205c27b7ccfb009e01ac11e8fab00ea3dbc6854fa98af6151a7cdc4c31a293e3e01d8ce2914734442fc87311a1a228c0fe8fab068e342c6778025009a01d47b7c7cb117e3d9641f8f3291471cc468685f9020e2f8c0868113199232d46d48d0b004a3ccc422883f10d622fc45187cb00ea013467783470a0e07fc2488749050a344c3bc86390d8a1a62799c025022632d41fc84bf1c8305ec6714da98baa11040cc47318bf211147204199813600fc2088413003611dc23984b10a8e15ec0cc8ebd0b02079c3a441859a1e06143988f610e6208042dc85fd0edb18bc31984411a1617147c08d108e6316747998f651f0216e47b28f6f1a1a17ec3b68f8b1a0a3d9c3e8886b104e1f4c41788b91a2e2f8c317862d0882342c2e48d150e620c7c6ee8da91a313dc6378838e9b5300947b387d3105e218c3e588bf107e1d8c79b8da909760fd428d84650b0e1a043d0863b0b021e32398c5a10b3a1cc41b1877907b634643b187a28edb16743b68f3399f6013c7cd476d9eca3d9c7c087d110d620643e588bf107e16e47b28f6f1a1a17ec5f1862d0882342c01285c91a2a1bb42db863b0c7a18fc689876d067e37747b88747050a13fc28183d51e661e2c2a383db1f0a1d8c2aa87aa867f0cfc1a2838e8edb16e43b6871d0e360e8c25d868708ca0fd27b7c5fb088a3e3a7b2cd110b8a3dba3a6c6ed1e52118435085470dc213647b241859a1e06143a64fa7905e22e20c2c1851f4e17f47b04fa78ba208047c447bb8f7621127d2c8bd115d06167b08fa51f4e345c1008fab1a1634342fd8d1103fa07ec110831f079a3414725832f19de13bc0c24fa784023eac68580251a1a3e9c67d804f041e34147d48f7c9f4f17ec1008fa703f93eae2fd84410baa18ca0c2c04d17c6009403887cb0f9222fc45e883f0fd20fdc1fc815b08da12fc0928cb5030a338a7d3c3391f4d3ea674b80709f4f08846824fa58bf634441008445084a18d478184f91a2a345c3748fa503f63d827d2c6bf050a1ab46898fa38c7217bc7d0c69711363e7e45f887b0b513e7600180e09ec3082c67d474d9a1e1d347b04f3b882e2622740c4bb1d011d362fd874d1a2e3cec6828f8b19f6013c2f98f9b80ee3e1e3e8886b10163e1a7cccd13092233227c5c5d11f153cee3a68d171ece1f44435880b1e7633ec7c8c04f1d4f17cc7534f3b9f2234347b387cb117e20fc2fd85d117c63cec18f8ddd03fa28047c084411a16009479883f91f1b345425d8f779a323cde7c68f370ec609dc1378efd1b520e3a7b3c077000201e279dc7cb0fa222fc435883f104e0d841768f810bf6174431684411a16009479883f91a2a12ec68c87630d151d367c88d0d0bf617447b38cfb009e01dc3e587d30fa222fc417886b107e229440588270e9a34147be8d0b088218b435f86d51a2617c479d828b0d2d1d367bb804f0bf617441b081e305da17c43a68d131a161b547cbc4410c593d9e2fd8f671a0a08c47cac33903f93d9e7c88d0d1ece0004026807919de1f2c2838347117e20fc7b84f679f2234342fd85d100ee1f2c3e988bf105e20fc4318f671ee213ac28b8f81097618b42208d0b004a3cc468a8f851a313d9e68680770fa221ac41387cb117e20fc18f836105da3d9c3a68d0a9f2700941fc4f918bf611142e88f8f9f0218b27c6cf370ec6093c6dc868a9f1708c47c4cf810c5d3e1637687630e353e0636d8d189ec33d846874ec18fa221ac40587cb117e20fc7c08f850882342c01283f907ee3cc425f8f7d097611b468a8ce31a2e32d4186832b00763b046774f85809e17ec7c28d170be63e1e0f08f7b9ef60a2c6894f85809e3df468585d50c5a346436c8d131f0717c479c4f81809e1f44435880b1eff078c0ee85f11ef6344a7bec02507f23cc425f874d1a2a0c346714f7b89223de61448cc89eef0c7c1918f711eeb141c6774f698bf6078c2f88d130db21dfc31684170e893d867b08d109d0312f42608d0b1d02338a7b0cf611a1a28042208d0b004a01e43e588bf107e3da27b9c257071d3dc62fd84250e9611043768d0b1ed634527b7cf671a153db62ba8e529d2f3a5c41f41858076006c04e8185071d3dae0128f309ed30fe41fb84bf08da3c5a7b3c44114011d3601283f91e6212ec68a85d30e993d963b2871a9ec317ec222842509f613e46778d17009a01dc3e587d30fa21f2445f882f10d622f441f88b91016209c3f48f5d19f617cc19581e29ebb17ec222842509f2345c27d8cef1eba0c7c1938dd1046234127aec4451eba34141188a989ebb17ec222842509f633bc02684f91a2e13d427b84eb1eb22f8c1b0815b05da049c6718f5d1ec21cd42f78d13090e3d8e0bf85469ec31b9c3748d150ba61c827abc0431ead3d7e2fe8e4a9e5b3cb46894f5d897613541fc8d0a9eb70aec5154f59803a00940108ce31a1613542ea8f578896104a74ec3231d3a01da7aac6e70b513d4e36c8d189ea30a240f04f4f8f8e063a7a6cf1103c13d2e37487349e93049c0ab4f478b3214a2788cf111019)) (q (ReplayFast.packedGroup 6 0xf0c7298597144d1db62f788b08b2b343c03487311a2e01b421385fb0c5a16542f7876c8b2b01b42138d0f0bf618b4682822100d23bc4677804d0e62345c1938f33084a13ac2ca8cc9021a01bc3e488bd0fba1fa40ad800b01c20a343b6459580da109c68785fb0c5a1afc68280691de233bc3988d17064e109427a8f330af613ac5f184890922151c6898feb0b2a34543748735116a228444f8fe50d2d16565f18fe703fe0a641498e4f1a3213442ca87650d163bf43d2839d071d3fae682822119de013468b8327050a07fc7f38d150dd21cd445a88af114222f43e7882100de3fa615c83629fcf134468c85950eca3bf41a683c507a21e927f2cd191f671b6436d8fb29fc70bec7364893917e224a7f0c45b0a8d3f7e2e484c30e1139b610783251cda3a9a7eec0e11fb722f43ee489d91662272422c2650b8a11b445143fb80da109c68786350d7e18cc2dc85d11a22099423683fb108a21ac44b865f0c721db27eccb5905a93e0603684270112041c6828209023e332414481e116b23e027ebc11f035d3e0635f806d084e343c16a8f811a22099456c8cb49fab00d40464fd389a6149a7c7c80d105e22927abc5d51ead3df66718f7d1a090fee2ea8d0b0b723e3c01683fa9fa306440b74fcf8512078440388b30fc23f1c07080951f853f360198cb49f9716542954fc9823e02227e3c10b1f853f1635f806d084e343c7c082d51a2209947e1cb0d19693f0601c80889f7f07ec7dec0f5011d3d5e26a8f569053233c41483789efb0c6468a8f5385f6273a458c6390e6a3e7c4584199884e023203bcbe3020e044c0cc8cb480db343c0368fbd00c6332402e8c7500ce33bc0348cfb009201dc686820b021a3edc7b3832b0f961f4468b88bf10d620fc4058fa70b3a17c47be8d131a163d4c7cb4077888a17ec105810d051201dc3e8886b10163e9c0ee85f30be20c7c68b8d1309f21d243a586a90b5e18b27dec06900c6332402e8c7500ce012467d8d05041e33bc1918fb69f2f17ec7cb4fb7821a0a247b38e9b03b93ed626085169f67344c31c8d109f4f082c7a84f9b8dda1d127c7c5d50ba63e6c6854f8b840208cc67d80550be63b8a7c3c035011138066868d0b19c612fc6828d15063213947004f2f9e5e145a036c06d18ea3e1c6874f899d4e1ba439a8fa710193e1e2248a009e7b2034689882f0be20a2c79e44e9806a021a272c4e50a6a13a27b7c4bf005a145c42e8861117e21ac41f88b707f2168439a4e8d824e12fc0ad85170fde20bc4314e4b849e09f2711c0330242021a6d4c1e105ae2d667468802961b00cc56cc12101111db67a98d12830b00b425f812707f2056c41e8177917a1fa2036cd0f030a05dc2fd806d0b722b64100876c95b33ccc2ce87e519f6013c7c380748fcb17ec1188fab1a1617147c58d1082ef34141108e4b00da3dbc6868f330bf616e40838be31b5233bc7c78d171c46013c0258cfb1992026c0c88ebd091e12442448e4f1f76342c2e28d111f122f8c0838191091e026c2448fbb1a163af414c87b70012079c6f98ce3097e2c340bb851710ba22fc3f2813a82ef17ec275872d084a05dc315813116b20e3c164827715b12c3658984170c5605dc58c813105920b441c78ac7073e2c32711c06d1ede34346d48cef1f1e345c79985fb0b7216742cf810717c601d43e987d1105e21ac43188a5104e0434664809b03223af4247849109120a146898fbb0d2e1a7468586bf05a21b142e4862f06c634646888d150e5a388c79b4f8f9e6617ec2ce8507084a110468585c91a2a1bb43a5831f068e33ec0278fbc9b5301b47b78d0d1e6616842ce804d00ea1f2c3e987d1117e20bc43587e51172202c7c78cfb1b52345c27783270e693e3e2ce8f758646078a6d4c10d19923ccc0838be31b52342c0bd8ce3097e049c09d4f6f9e6617ec2dc85a10b3a11143988ef1084a18cc68b8cef09d60804026832700ea1f4c41788b90e693d9601f8fb29ec30cec1b94f5d88b6124a799cf651e193bae19283231eea345a773c04f0be63baa036c06d1c97044c65a48a38c72197a036c8a300da3d821f2c12702b501b62fe88a3040207f418f81fb079a01b45f18221059604346828cc91c960ce4197809b052633bc68b838f07ca3b9c6868fb509de20f445e87e902b604940938f8f00353b9e22289e691472f8c451804d0096044c6778cc9196a3bc404d8d0d0912123c7dd8d0b1e66210c45087e71dce338c774c03b1b4d3b9e0048001097e04ea451c8a31a2e041c7ae8cfb1dd232d4786810919923efc6778ee70be607847b781e29dd33edc7b288a31a2e3d7467d85f3020e3f0467781911d7a0a147744ef18bf63bc27e0cf651f7f17cc1958fbd9dce078a7aec113196a3d747b2c5fb17c6007401280211a16338c2ea84410822104c23b8473084a13347d44f5d9eba3eda778c4451de13d760898cb517c6026c244848f1f76342c03a87cb1eba22fc7b28d0c9f77175401f84410822104c23b801b1f7312c42a34fb7821a33227aec7c9117a1fa43e8886b104e1f4c41788b90f9622fc41f8f5c9f6b026c2fd8d0d1e66342c01f8441003610942478fad896a14227b7c31f050a3842451c8a3021a044c6648cb51c821cc46868fad19f63dbc0278f7b1f6a342c7be884510d6202c0f085f11e4d3ed62e8803f08823ece23c84109f5b) (q (ReplayFast.packedGroup 6 0x109c21284eb1eb2202445087ed100622f43e485a7009e01bc0ad8113024e3c5a3f0c06d084e343c2fd85a7009e2b846778b011a1a10c4685889f00c6332414481dd1006201c40488bd116622843e487e10fda24d244fc06d084e343c2fd8ae119de169c44f87ed114220247bf4b018b4e013c68787310fca018c7bc81dc95c3019c2838424926b01b42188d0b0b4e013c44f8063199204341448f9d00dd227e68785fb00da109c5f1842509d615ec27f815b0e9a3d0a3f2c803117a1f242d3804f1a1e1cc47ac86e780c6332434ec10d00dd169e67d80691a1e17ec03b806d084e08c47818d1503fa0ce468b86e903f60a1431a86330fca1afc35685d11a263e8c68845958aba138a28acd151a0a338c18c84e505f62c0203bc5151a1e01b4213869d00ba169c03b8fab0b2901de3738d171a0a01dc67d8d0f0bf601b4213869d00ba109477584eb0be6169c68a86e90e6a22d445088090402078c0ef805310f70a2c7cc46e79a0a145468685a71a2a01b42138d0f0bf61a7402e84250af601dc67d8eeb09d6141c27f8cef0dce17546858e01097a227c43d85f11a2612446648055051207744038809116622843f087ed02b63f1c458c00b01c1227e34e85150b4e343c2ea8e01006a01b4213805d0402023243dc03500aa2f8c0f1880911421fb40ad81250036118c50b85610a8d1b9e682807719f6343c2fd806d084e1a7402e84251dd618b437385f11a26124435686a119920a2457087658e7616da373c69d1a1e01b421385fb0c6608043168d0500ba10942838cef00ee33ec02a84ff0b4e34542bd8eeb09d62f8c0f18ee3100a338c45f874d10f6342c2e48d191f663d5444f45a79a0a01dc67d8d0f0bf601b4213869d00ba109477584eb0ba618cc31682010d7e22c468b85f30dce014c66484911a260a2c0ef880d105e229445c86970b4e1cd2373c8b11a2e01dc67d85f30d3a343c03684270bf6174c316805d0dce00e47c046e79a1e17ec03684270d3a01742128d0500ee33ec775857b0a2a174c31982011162345c7538803117a208427585f3101a20bc45c87350dce24d4280862d06c20bb468c871d0e421d9427080351f0124d628484ad1e560d82458cd0f0ba61bb468c889f80ee33ec68785fb00da109c34e805d084a141c67780550c6618b435f82011a0a3bac7b486d91f663cf228ac07719f6343c34e805d1de233bc02a87311a2e17cc68285fb00da109c2128eeb09d6227c68a86e90e6a22d445088091d4e080428a489f80ee33ec687869d00ba3bc467780550e62345c2fd806d084e10942758d050ba63c0c31682011f163a9c67188031f0e22f408388131f8a047c7bc474d8086104c20884db1fc11a7603b8cfb1a0a31d444f806700c633bc191874d0d3a0d3c4f0469d80da343c2ea8d0b086234342e88d110b5e3414677807719f60c8c664820f009e17ec27c87450ef23cb42f882910c72078c7c7869c8e9b01dc68785fb00da109c3a6489f80ee33ec6828c751a1e17ec0368427084a13ac775889f1a2a22c468b87311a1a10c4685823d1f5522c6107804f0be63e2244fc06d084e343c2fd80770ba61d3611e86328e6715b472946ef9f7632d203bcd0f00d201dc11985148b2b3f5470045159a1e01b421385fb0c66174c68a8d051faa338c18c8f5280ef343c2fd806d084e01a42128be318ea165468684311a1617547cb80770d42121c3568e9f03fe12cc39d82e70dde1be203bcd0f18ea01b42ca8d0d0862342c2ea84270bf601a4212857b1a0a145418f81ff00ee345c1938cef0a021ccc3a685951a1a343c03684311a1617542138d151d0217ec03484250af634145f1848901f603d42a38fbb196a044c4a984db19c60c6417d89348e67343c2fd8069063e07fc1428fab1f2e1afc10085d518ea3ccc0368427084a15ec3998cc90926012c086845b08c201bc2088e4d0b6e1f4401f871110d6048c49a881906ae0b5a399cd0f00da109c2fd8069084a15ec5f18489052603ec07a85471f76136465a8e210226344413e8265124501de68785fb00d2341463a85950a2a0c7c0ff806d1a1a10c46858f970baa109c212857b17c613fc399874d18ea16546868d0f00da10c468585d5084e01a47d5807701ea23ca28acd131a1e31d40368d0d0862342c7d582010baa01a421385fb084a15ec2758be30a2a345c2f7889f0dde34543748735115e22f4410836105f6338c021841309b6389244fcd0f18ea01b468684311a161754213848908b63324208810d007e048c47946ef9a1a343c63a806d0862342c7cb84270bf610942bd8be30dde151c26c8e4d0aae289c3f4c511142d1bbe2ea8535095a1bbc38d84131c9a00fc33984808a2b343c0368d0d0862342c7cb85d5084e17ec03484250af62f8c27f87330a2a1d36249853708b610447528e4c8a2b343c03684311a1617542138be30bf601a4212857b1f563e5c27f87331a2a3a042838cef009a080479984eb17be035424480770a8e01bc2a487d30fa21f24417886b117a218c41387e90a2a0d8c0ae83dd0ade3d3a399c5d50e9a3ca431e86630a8e136472645959a1e01a47788cef009a34143988d17064e17ec0368427084a13d4799857b09d62f8c5f082210b2a16e42e985d11a2a3444374876d1a2612442438cc90a8e04342a4806f0fa61f2441788bd11721fa4399815d0aea) (ReplayFast.packedGroup 6 0x1d9c671812b1cde186468585bd1a2a0c3471945979ca6001421d82250b2e1daa397c0050bda08940f08e2510f5165e6e883391a2e13bc4c5407984ee001463a80770876142c112860b048201a4304842508a61cbc677833703fe165c41787d31c56338c0108ec100f11d9e01080748b2f00145f1888f0b2e345c2f586190c363cfc72485b90b7a1afc6888d131a2a346431d87630d020ff479b472f80d21824002843b044a2f8c3978ce3008638c43e987c9105e22f4431888f0b2e345c2f584ef1e16186430d8f3f0a2e0c7c2dc85bd0d7e344425d81ff1eee3452397c04d000a10ec112802100ea1f4c4178863111e22e42cb8d170bd613bc30c861b1e7e3ed428b85a10b721afc6888d1509761cbc68c87630ef23ab43d14597914a165a13bc00518ea01dc21d850b0c1634141238eeb08a609dc021876719de019c09587d1009e012c67d8cc90c1207ec40cc0fb00351f460958067000a08943e88d170bd6206467d83251dee3edc3648f989033010c30481fb00360a1404980fb1c6233243e4810d1fb91f4600282251d021dae67d86ef000a08943e987d1105e21ac447880b1c9238947cc47678086001421d8225009a1dac67d8dd10ece0c7c68b8e311d163c2a3b5c04d000a10ec11285ed10323a723b3c605000a08945f18dd100d207ec18f82851c621f4c3e887c9105e21ac45e888f104e1f74724876706c6344c2ce8d19053a1ab414a86b30c3a332419f86cf05a2038468880950bb61dac65a84790d0138c6002822510323d9a3b3c0051c92186468985bd0d663ca468a4277800a182c03b850b1dd6114c63a8d05048e10ec1128be319c638c40338277009e012c67d8cc91ba218240fd829d05260d0c19e8d13071e3924446886b0fa23d9c0898181196909de0338021000a08945f180750fa61f443e4882f10d622f4447880b104e1f747248d130c021244664810d1c4a33ec6e881fb1d020c7c1a1833d050a1ab414a8d1706c203841c785eb1a320bec04a8f3f1a2a32d4688876704ee3b2a718cc7519c60084002860b00ee142c77584531a0a091c21d822519de01344c5807509de1f4c3e88d17105e21ac447880b104e39247638d13092233240868e3119f617b474e4e318c0a37440fd831f0d660d847948e309dd701dc63a80050c16091c112843b13113b8e304860119f63ce46894ec7800a01a40318cfb1c4a3322760c06717c604340898cc9196a06440b781331d4b122424781830a8d3a061a38dd09ca7013c0268cfb19de390619b8dd09c4b17b47d340779a1a01dc63a8e21800a08944c74e018b7e17a436486169a1f044c0394bdf8c0e3e5249ac63d0a8d01de002860b048e090463a822500ee33bc03283370c1213ec6ee842502e20a140818427087e06246648d0b0096043401280e500e63a2c3ee481982263c5203bcc75009a001430582470482089403b842700d210fc685802500ea1f4c417888f114a206468b84f90b2d206600285eb1e1d165e00283391d661d2414286bb0ef2344c2f486c90d350fee3e98ec70c2d01de63a804d000a182c1208be307f60c7c03486091bba10942bd84f909ea345c03b8ce3004228042198d0b103214ac49a88f3021a332424485970a8d24d607a8123007e165c7f0840e903300142f5822517c6133c26985471a2a122424385bd1992344c08686c900de18543f6cec70fa501de0028be300ed1f9635d8e4e8ddf01d47208f668b4f1b3c30b43fb809a00141128be307f6338c010812700d21824212857b09d613d40ad87ed11421f3c03a806f086604346858cc90912151c267893487f701a4304800517c610942bd84f500ef28042198d0b00db135472b852b0aae3f82002c06d084e01dc0028c7500ba343c11d8fd519c63eac68585fb07f63f3404640058b4e082c2d3804f1a1e17ec0368427000a33bc0338ae1084a3ccc7788d170af6140468685f30862342c7008bdf113e0782002c005063e169c0278d0f0bf601b42138be30656345c3f28d0d0862342c2ea8f970d7e1bbc007806308261044664855d021a0a2440c8e210a07140c7604e218e9638343a486f309c616043a6481988e611c465a8f0d1a2201bc13287d105aa21ac40c46ef9a1e01b400285a70656345c3f28d0d0862342c2ea804f0bf6109c5f184251e6615ec27f874d19c6049c7008bdf00de1f2c3e888bf10d61ec440581e10be2003468980930922121c6648f010ddd2f7e68785d500da109c5f18bde9c033dec2d347e5800a0c7c2d3804f1a1e17ec03684270e6213e4031874b0e9233242d7862d0d521f9468982890be2078243fc80d0b5220bc43f46e780ce3bc2002cd0f000a175468580250b4e013c37380631992043414481dd113f200c45e87e18f9201ba373c06d1a1e00142ea8d0b086234342d3804f0e62227a002c5a7009e343c2fd806d084e2f8c3f08d170be6078c40188bd0f921b9c68684311a1600146778067084a3ccc2bd850100de2f7e0868113199232d4244803f0a8e133623b8410800b01b42188d0b0b4e013c2f981e3101222843f68803117a1f242138be309de056c002812700de338c08681130086332465a8413082211cc26d84cd1603123c2a346e78b4e013c3f08d170be6078c40188bd0f92343c7ac86e70b4e013c3f0889f9a2e17cc44f81e2926b165c295489f9a1e3bc467785fb00da)))) (q (q (ReplayFast.packedGroup 6 0x5f468280771c7a016c677800507ca1824213842509d615ec6888d0d1e1a3ca427a8d170bd60c9c3d88d0b00723c740468d1504021ba439a8185116a156c30a47b182fa341403b8d111a1a3ca468b8cef064e38f4304805b07ca109c21284eb0f6200d43f78cc9161a32d40148c750f66056a63ace3d0c1201dc02d842509ea15ec6778be3024a3c7c00d84630a8d1fbe71e807702fa0f94213805b1a2234347ea8201000a34147948d1719de0c9c2f58609084a13d4786857b09d62f8c24484910a8e344c78f86c918e91ec6002817d1a0a01dc6888d0d1e52345c67783270bd638f4304805b07ca109c21284f50af613ac6718127005a056c3f587ef117e20bc3d888b90e6a1ba468a8e4319923c047e14e4397c612242a384d11f963462688ce3d0c1201dc02d817d07ca109c212857b000a2f8c285842f1a1600e426580891d1a392c7be8121050614242a084b513c2006c721838501490a0e65a857b17c613fc3a685db1a2209944d2827d84fa0dfc1414e4b9d1a38f403b805b02fa0f942138005085e342c01c8be30c1210942bd84cb1a2a02246828cef0c160c7c1938ddd1a2e13fc0c28f2f19c61d342ed8d1110c6048465a82651c96268a797c50b0272130417d83191392273427186ad1e4f14dc2494e8d9c7a01dc02d817d07ca109c002842f1a1600e40468be30c1210942bd84cb1a2a16f4100808909d633bc24880f501da344c6ee801b0bd21b2418f812518eb31d430a44cb8072177c742841109b2132c7f048638d5a1b7a0c2c077007200145f186cf0d92344468985db090e3a1470e841082fb01dc71e805b19de08bc0be8d0d030a182422381fb1faa023404782851f7a338c00e8033020e33240938cb5012a03843ef88bf0f623c020c2c07702fa343471e822f00b633bc0288cc90c12111c7df417d99de06140288cc91c7a01dc117805b0c1207ec5f18dd1065e0cc4149838f063e3c2c68b84ef1f7a218c0be8ce290c700142f58077084e110c7b78d0a830b38f403b822f00b618240fd8dd106620cbc18f8f0b1a2e33bc27780050bd62f8c0c284270886342c2df8e8d19c600d40438f271992388c0be8cb51d320e3c04a80291a260954364801b0c2604944314f2780ee38f402d8cef000a0a740758d1300361b24092861318eb31d40ad4e3d99de33ec7938cc9000a015403b8e3d0886342c2df84270bda08341448e2103c13c9e02a80771c7a110c6858005084e16fc2f68e8b1e4d3cae36086129c7b015400285ed041a38f466484911a261b2414581e1101a20bc44788a50b3f1a5c2cf86149c7b0014106807700aa01742f68fce90bf03b400d418590be01dc02e80051faa023467180391a1616fc2178184930b1b2430a47b39e021ecc3f5485f90be01da45bc23f1309218e72a888687cb3cac6868cef00ee001468283e519f617b410883231dca20344178863111e39bc30c8d0b0b72110c74284bb0a2e217e27584ef06a2345a3d7c039088602322adc8a111150f960028d0504463cac6868cef00ee3cbc2f584ef064e1ebc2ad8361105e0bb43f783e502b6338c0928035029a12ec28b885f10c22284435888b116e38f2797cd051e5634346fdcdfb1a2d3cb604a80e09d8301dc00288e701123f1c01c80351992342c671829d1c6617a46894eaf8d5a1b8a43dc02d10f537ee002822300ee0174500898f010a110c4798d0b0b7e34646fd85e91a261dfc75784170e913abe111898f03ce3b044dd8825057a2284445861c9bf7001467780770446263c500808511e6182c5f18e331cde338c44588a1104a217c7608eaf1a261b245158dfb0dbe145c25d84bd00f23452757c77f1d5e1d2437684eb1e5d3b06760898e9d1708347454f2b80ee111c5004f29888e13e41a84f178c761a0278ac189035d3b2e2ed8f649b6f0f346db4e99845e016c74c8603052a0a6c7654ef182563bc2787c2ed02993c3603b80050b7a16fc68a8f1d1a153c2e02d822f17bd169e11185a68ddf08443774ef1868e05ca775c12b0036031c76ec56508be1202765c1fd1d8f0cbc1c74dfb8c0e13ac75989e10e921d2c0aa83d50dea25e42c2819b02fa37ea760c31f03ce0d8c756c2b913753a461068e4905163a4274ec3e9035d3a3e22d84808b2f17fc2cb4e8b85161b247494e53807211347834e33805a39bc6e3887a9c6308447538e219d1e186263ac17711092f8619c837290b3231442c487b8b7e3c92413ce750a8e04cc25c47d1825e151a3b5c4db1db9156e2f5855a8e5f121c2a346ef8bda3dd22cbc77f0e891466084807284ef01941a38eb280f317647c2407798ea01dc03c82770a31156e44788b91c791466002822508763cea13bc27718ea01dc03c84eb000a182c120851919de14042838505000a345c2f58069066e377421d822517c6165c41787d31ece041c0868cc90322346424483e90ab5165e0028be310c6223c2cb4519800a10ec112804d0a321bba2cbc6190c363cfc28b85b90b7a1afc7c68d108a3313ac0348005044a10ec3e9882f0b2e377414287c9117a1f744478863009a2f8428b85191c92152c689829d1992043420b86bb01ca2cfc58983bb1ed9165e45c888f000a0c7c19c8d170bd638f213bcc75000a182c1238e2080f3001463a80770876089413b80791ca6165c6778e4119f617b4397880d100620bc45e888f0f92) (ReplayFast.packedGroup 6 0x36ee37685969a3f17241fc4d1989aa104a68bc583079e066a006c00d01c1345601c85d50821220e14488829a2717e43194d1185c204da686c6d90c59342e2fc8f9a9a0b180c0fe801b19f70b9409b4b2989862ca2006cef3001918763f788408c3718742ce861a99df176c7474ce389ba36b2664c05d10f532d62c2819a98eb117c05242a9879a0aa23dcc7b910152f8e23483f695c321043f786d30945233e6e388ba918b22ec2df802d1c0922fe2318492917b014c14485ed03c122ee2df86169173180421248b58ba218b2459c4691ced22be2de861c914f176c20848a18da61b4468f488f8166006a441c0e11dea0782440c60303f521f6304842490f717ec212487581b23952439c12b1db121ae1058fb681e7017c07948698bda3bda433c5ed1d15169e2dd85a690cb17b474848618bda38c242fc04f1cd9217602f8e1090a7017c717484f8eb6151a426c0651de1212e0258e249093013c7f148458d8a211241fc04f1f4d20be3a88e5e90571d54734418f82f2063a0c6c1790319062e0bc818a8ef71d4c3bd475f8ea21d7a3b0c7510ec11df63a9877c904b10bc43d47e590ea1f92410c87510e51ef641787bc903720bc40d47e3905e1f8a3edc82f0fb51f4e41787d28f7321ac3dc481d90d621822e7c8a70b9d203e453884e901b229c42445f5917617d23e0c8c50f810de646283788a63233c2984803914222d23dac8b30f691fbe459885285bb22fc16e424d917e09323ebc8bf0fad1eb645e87ac8beb220c2fa45cf9102173a2d4c87d0b5114c643285308fcb21a429847c190ce14c222cc84d08b11ed6425845886f320ac1bc42dd903a0b72126c80f049900c63e08030801b1ed400647ad8f5a00323dcc7b900191ef63de800c8fbb16d434147d18eb23aaa3dbc5c71d851ece3ab8dde8eeb1d543ba478b843a39ca3c4c7571cb11e1603087b68df31d6437c47778eae1e123b9c7570f111dc63ab878a8c8b1d6c322476f8eaa1dca3a6c7550ee114563aa876e8a0b1d543bb44cb8b021f921f2c60515c10d460328f5e85230f4473142838eae399a0c2c0691bb905f62b18dba81cf0e241c2834a80ef3f6c41e400582fa01dc0c2813b1a0a0014111800501ce05f40c2860915c2345c2f5807700b2109427d8d0d0a0a14045f182831a1610bc7198ce3006a04ac00d84631ec50a0e073817d0c1201dc02c84250a0a140409d8be30072132c0448f7d02561d3400d85db08c61dac775840e830b001467d80e702fa0a4427584fb0a02141c2828d0d1a2e0a0c1a88cc9030a1f4468541858922344c5f184890a8e01dc0be80e700b200143058039011203d40c2828b13721b7c2ed847508210d46029807702fa00142f680e700b20d4418f83e51a1610bc7378e33110a338c45e8df30fba0a247e3818901c90f9602983e5000a17b414481851e990d461f280050bda01dc5f1855b06a2078a1b1c42f1c650d46217880d1a1620bc26588b91e963452148c00519f617b4073807702fa016421286011a260a446868f0d06a203cc18f820d05161b2478881de86a301dc0be8059084a180468980050bda3324029820d0d923c44771429181ce01dc0be8059084a180468985ab06a2345c0028cfb0bda14542178d0b0072104422d87b31992124c02982910aee16042c187ef1a0a08441928ea7101a200c41788bd111e2294410836307b6167c35f87a91a311fbe0b88333054e26ea3d9c07702fa016421285ab0072104422d8e850aba2f8c247854702661eca28ac0e714010f9603b800517c616f42df8d150996342a073c07702fa01640028be3084e111c2218d0d1a160f9467d8515006a04ac00d813b1a0a105c23180e71d9e3bc42c18d170bd61fbc70484bb097a34540bf8826827708bc72040e780ee05f402c8515006a0f9467d812b0036024c09d80050886342c2df8427082e3b3c7788173031203e468b8337199217ac68287ef0c32221444588bd11421f7441280e71fd2037a3f7c2230009145603b84471a1a0f9467d8609027600142218d0b084e338c25f887b107e22fc42e851709d61fbc6868d0b19c612fc0be8077000a17ac2f48d171a263c2c13b83470d761454376874e8fdf00140be8e33040239041118d048fcf0cec70643e5884e01dc2218d0b000a04ec2df817d00b2105c1f2803502563b3c141855b00a633243d8c0f90035156e2f68e2103c50f96213800500ee110c68585ed088e3434671820d1c6504ee0be8077063e111c21380590886342c6868005082e05cc092812b19c600b425f887b108622843f3813a85070834002417d82fa341403b8e3d00b633bc0028be307ca014466486090446156c212857b0912124468985e90d921ec41418d0d1e1a3ca427a8d170a8e185444288bd115e3c647918d14850733bc1f28051199238f4304807700b6156c212857b02fa2f8c28587ef1a1600e426580891efa03b408d801b05063eb23f7c55b000a1f462178a008f67217c04447b199de0f9471e860900ee016c2ad8425000a05f468280511992088c18f83271bba345c07a84f91a1a02247608039085e342a2adc55b000a05f4682807719de0f942238d0d0886342c21380511992088c5f1848f091212446898e0b1c0e392467184bb111600d4450882506c20bb40a6817f0fa1156e677807702fa34142238d0d084e38f41938dfa87cb)) (q (ReplayFast.packedGroup 6 0xdc6b581b11a450666036805b00ee315422882331ef617f47ea8d231e0633a410a8d9905fa2a0a036c07700da06646ca8451046617f4781419980ee01b478e8d6b05da0d5411181b10332348a0d8c5bf005e06ec7078f7d110e186c2158d7e80db0bb402d835500ee36640d88d23063208542e586ef046636544ad8f7d10fa13d427b8d7f00da35ac017842b0376376e70b861a80db01dc18c8c5500d9256e22380768ddf01dc2238fd483630d5403b8199845600dc02d84470c12374478381fb05be0f341a6407798aa362c0d88d23006e01747af8f7f1b2a3e142218d6b1afe1b4c4ad8d3d1ba201dc30481fb05be0f346db81d10bc2366425e81991ab6088c5528aaf09ca1b7c1878ee283333e142218d6b1b1606c469180371ebe315403b895b1a7a374402e860903f636dc0e885e11b3212f418484e5142d01de4ad8d3d1efe36547c28d7f0da6110c6b581991ebe01740d88d23006e1bbc0838c55039e074c12e85ab03f60a1403b86df1102338474a82231ab63a641388ddb198d3a5616a8e950c35256e7c284431efe36540cc8f5f1e463cf2197c5330a1101de7c284431ad6362c0d88d231ebe00dc0e985e11b3212f47bf8d950b56073c6bf86d30dde066402e810718aa2634111820d1ab634f409d8dd103f6256c67b832f06620a141278ce100a20e3c1388077198d3e1602e8f5f0362348c01b808c9f030e8c6de4f7f9ebe01740d88d23006e112404641999ebe01740d88d23006e06627afc1b11a46362c11c8d951ebe10d46bf4f5f8dde06c469182391b2a3df41158d3d0402186c4428839117a3d7a7bdc239006e016c7bc4f6d8bae07427afc11f19c13cfe70788870c2d3cee36f84351599398e2568fa883631bbc0908e630362362c663827d04c23cec2218e629e7735fc4ce84351b2a175468a8e850aba3a3a731cd6b005e173437781071b16047c0908ce11afe331c214826108d202547314eb98242331a73dc8470f7e06ea702c219040608546ca8d3d06a2356a377cd8b0dde007401c8037006a00cc6b58d2319d2331c25f82611cf638141308f7b1efd39ee21384491efe08646ca46ef8dde362c73d8ce11d7208047194eb980b2022402c8427088611246b58d951afe1b4c30d88871ba620944598ce91d72331a73dc6ef00b2362c06a8e7b084e110c2248d6b1b2a35fc2df8f3f0da634f409d8d5b0446186c4438dd31c1e2094674812b010e08ac79d4f4d80a60a242f68da89c4b025466346ef8dde33847128d7e9e7f109c7af4e058402023a377ce05198e00cc02b86ef010d3c8e2138057088611246b58d951afe083479f46ef9c0a331c67b8d8b04021bbc6918f6d1f0234f411782331b2a109c04d80570066110c7a68d6b1e9e17a46cb8f33053a3c8a7c0c4270dde348c1008443089235ac6ca8f4d0bda3d3a7b6ce05198e015c7a1c033011134362fb8d0c9d1b0a2c7a146ef8402026c02b8c55046a08ac11c8d5b1a7a365402a85ed0dde20e44428e6f1ad6178c71384431d0a12242478e150aba3ee2702ccf71b163a346708f6d00ae38147e08d6a9c0b023c1008057014e3dec7c082611a4608d411582391c0a356a7c0c089133a00dc13e4e059a7a38146ca4f7f8b9a06e46e683f89ef710a46bf4f6d9d1a338402b80a71eda3dec22184491ad636546bf847f0da611a44a489110dbe08344408d3c9edb3db47bdc1171afd3db6100842719ee3db469e8f7b1ab608d411d8d231b2a009c13085c10bda391c70788870c2e3df63698d7e9ef70d54191834f11c53db6053822b1ed93de62fe85d71edf07f40fd81d31b6e0742746cf6f02163a327bbc5e303a53a3605384431ad635fc23f8e8c9edf042c053805d011200dc7b6cd2304fa098446e4f6991be23947b2c2ad11b93d8e2f181d09ebf110c79e4f598af63d727aacf571ad53d4e01b808695130d541a783231511381602a83231c093d3e01785c10c2e221c6e98e0f07ee06e4232825d1e093d366bf86c71e8712446cb4f3f8bda3d0c79f8f4b8236021a7a1c0331e7f331c36988ce9e7b35fc6b5820d1c42338279dcd231e1f00bc1fc81bb09763c3a710c5ed1c41376e014809508d222cc6ed80ac9e7317b410981e08ecf109c21c887b1b29121602782130ecd11fe23f85370909256e30480f503f5255e4ab895b0a1a254a79bc6770dbd3cce14e8f2f8c0607fa440c29d1101233e46788b29e47006c08282e5079e0d3278fc4b70dea04da78cc6e91e621cd4401884295c311a457088b29cd309bc31f8e6880ef0254014846900ed3c561e283ea9e1b162c3e0886e9e030b7c1894ef78c0e07ea77ac17b06313bc630987351006222a775c2e70fa13b8e14a838e9db3095c2db4ec3854a0e2412a801b026e3b0629d854109253aae16b800707b63c52072ced51ce5038e6e3861a800f039400380e29d23221c3094e8d88d223a2745c4dd082939ce2c1819a9cdb190c734c09d04b5399e4128dc70c2539962e2809500520994731c0ad1bb60fda72fc4df029939662338e769c9718742514e4388b611ea71ec3d1071d38ce02c80869c6316ec36686129c5f01543774e25822223ca710c5bf0da6185c4428839117938460bd80a49c170c9c27789dc9c0f155c23d4e058b7e156a6fdc45b1cc90fd635686e080ef038403b83f49bbf050c09b4ddd8b7a1862459c0291165) (q (ReplayFast.packedGroup 6 0x394e784888d0c35390612d838e9b2f190c12d4c538b6a16b43904c518b8217a43648f3f1d31146600f804b0a312f8e1148e409603044c7b34899808a104a1fdc3fb00e513de0368767195901c627b84f50a8d001e0038d9500da32b40388767887235fa038cd97000e36546bf807100da32b408c869b9ece3c244468e4889b322347848f66800f01b46568007023235fa267c04319c5001e00380711b2e01b46568c5500c635fc36584cf000201340278cf71a7a1b9c6c584371ece1f2c3e684d91ba6383c3f78d6b0d36348c3f0803d1dfe331a34dcd7f00da32b43738d8b086e018c5f18899198e33a404d8ee8899f365c0038d7f0d96018c2fd807100da32b462a869b19d2008403787c90f9a20e40bb88171f0634f458084270ece10dc21684eb1b1635ac37384f50baa33dc04b812702b6133c18f841303fe00fc0228285198e348c13082d49603365c038806d195a1a6c674802100de1f2441c8f831a7a1f343f787cb1c1e374c0038d7f0d96018c62a84d91ad63bfc66388991a4600f43f0489980da32b401085fb0b9a06ec7928eb905fa362c6ad8d99088a08c478144d98f9a1fbc3e58e0f1afe018c62a85d5088221ec24484a308ca393470a895b1cc6348c01f84d9198e36642e58e988d37001c6bf806300da32b462a88110d3600740118025003e348c6b58cc70bae11042098e1510f6136c2398e62902301b46568437085a3d546c5469b9b2e35fc365807100da32b403987cb0f9a374c3f78f230d3601040218d2317c635aa34dc69b09451f861168f788d3711942348d6b0d3317544ad409789122c02003cd9700da32b4670804b051a043434c8fdb01c20254663817b19c2001c6ad806d195a365c34c8839012e34f41188fdb0096043414680e1012a331c6e88331063e17f403481fb06a233dc0bb85a300e233a4093806f0f96374c0ad84eb10f6109c22084451d8635ac6c5803d1e4a17346914699800e356c2d1806d195a043402580710fc1168e0368cad003a008c0108d2319d20f7611b85d704d30c240e9400780da32b408680711b2e001c0018025004235ac6748f571b1609a43e48f6705df10dc6bf426980da32b4086828d00963f7204bc5f1107d002e17c8e9a800f365c6298c5100e20a340368cad021a394c0258f3d0f961f2444c87cd102e3f6c00380e10016025c13486cb1afd09a670782d505ae168c1c983dd0aea1dec46888d510220de43fa826905de06340dd83210b420b722d1c6990b461a6a729c06d195a04346cb828d009601c400f80951ca63cf6036806f19593c762e683f69d37172c0dd4be38b9a2f8a411c45d0c89114616f834c86c3208c1b0419980e601de74d81e080e3365c0368cad00ee11446ca8f1d00e2331c01e81989e3b109c100806d195a082c10b8d3d1a4617f42eb863280e311446ca801d00da32b41058221042e044c69e8d5b1a460d440228cf71ad6013403887cd0fde35fc77fc06d195a044c365846909453a362fd8e71888a18ca729cfdd0f9138160328f7892b71104208445180da0894656444d8c1207ea03bc06d195a01dc0ccc2171a4501de0368cad00ee082c69e4077840201b46568c55044a36540348f7880db01dc036805d088e2c32036c44d040201b46ad822f1a7a114467b8055047636542f682351a46331c01382611c8e1fdc41c8f51033111362268d7e8fab111c046444d80ee1f5401c844d1df11f56663811708a233dc6b5802908d2256c5708ce1012a014402e845119ee331c7ea808d19d200dc0938d2304c21eb43ea80ac95c3047c0474451998e01dc7388e531ad6381421384511afe365408b8ae09c0b331c03b8e711ca635ac78380371a4609f470282611afe11a423f8a609ce301b46ad8201046a08ec1178d231b2a34f42e082611d321fdc3fd8839102e22f46708d7f0da6045c74682d49c4b0fdc6e386168ddf046c04441b185120772036c07700da34f410481b11b2a114437785f11b2e0174373849119ee338402a83231afe0a2408881dd100e3bcc0708b0d1c491bbe3778e709d33009c13081b88ddf01dc74c8d230b9617343774e99836236540368d3d04120d5403b82391d3233dc1a78323151539c60d88d9500da34f410483551dfe33dc1a783230ffa20147078e711a4608e45454e71836236540368d3d041201dc79e8d6b1e3a3d5c6cc8ce905f639c279ec06d1a7a08240178eb9037233a41308f2382f6331a77fc1b11b2a1b9c03b4eb9805a0bdc0dd4e9988a200dc11c8f068ffb01547ba41b180da34f410480770bda111c7be87fd0c2a221441c88bd0362338402a849119ee365c27d828b03be0c7c07947fd80ee16fc2de86ef9ad63c746cc41b18bda22f40ccc1e11d1a3382036c077088e3a641158d2300da0bdc674807705f2366478e8d6b00b63e1c0cc8d9504463df46bf842b0c36221c6e988b31d7101b60cc8d951d3208ac691822300da016c03b8c55036235ac3778ce909aa38d472b812f10fa159422d84f70a8d1bbe03b8e990456348c0cc8d95044606c46b58f1d1b321bbc2e0805b18aa00ac3c587f70ffa383c45588871afe1b4c30a85a50bd21c246cb84bb1dfe22e4248840f09ea13ec670848719ee01442a381270f5a11dc7124e9980da016c7ea8ce91d320bec17b8d991a4600dc771c5e103a53a6602d81991b2a088c04686ef8072) (ReplayFast.packedGroup 6 0x4da41fc79b107d2206323876090eb06f418a486b883e16da425c061003520fe33a8dd48b1323244108588902319dc064827e901f0f0c3bd87d79b3e063a3e7c38504f51e2e1e382a48ecf13242a3469d8e5a1dea237c8c7101e11ba318c27904a61a0228cc4df0086229a0e7c041039d13760a787270699136e0f3829e899b173474c43dd889233221b0c00b05f20d82177c02f00163734798420f80be369a0d8c1191ecd05b609682ea827b03440ea406d80c23cca003c06d0922001a084c6d30c2d037e44686168157130c68f40a780c22202036c06d195a137469e813d014e081405580411a45029e084806d195a338402580a71ad6009410780730f9220e426e8d3d1ea2037c084806d195a338402580a71ad6009410780730f96383c09e84dd1a7a16742f68d951e7a3c8c69140df821201b46568ce10096029c6b58025041e01cc3e4883909ba34f406f831f0361037e084806d195a338402580a71ad6009410780730f923f6c09e82ef02da06240bd8cc7012a037a177cd5b021201b46568ce10096137469e8cf7064621aa169c5b50e4105b609e812b00ce05b2107c2d319c104260538d6b00da32b42168d7e814f04f426e8d3d00da32b4670804b008602ac0538d8b1eae36540848d230046083c17782d380da0434656420f8f9220e44254109827a010c05580a71b16178c68c40ab827a137469e806d195a081410782131a46356c1ee8d94814f04f4670806d195a02ac6ca8d7f021e204405340ab80da32b4670843b021a029e7ba84dd1a7a01b46568ce10f9220e4053884b1b29029e0538cc7027a010c0038c550baa11044ad841308e612343b540a7827a010c26e8d3d19c201b465680a71b2a084c2f682d319c636642de80ab1b1610ec28c87ed0c3102ae0538d95027a010c16984dd1a7a01b4656821319c2042404a801f00961354207846501561f2c177c76700e502ae0368cad003e1f5c05542d3884e137469e806d195a33840538d950bda084c28c87c9107220fa053c5d5027a010c4ad845b027a175402184410826136c4ad80a7090104f626e8d3d00da32b4670804b000e31546748021027a356c10782d3020e01bc3e582ef1ba633dc318859d0bda365403386e71b161a746b585d5088222e424684870a02151c091803f09991a7601084311e4918c6670806d195a012c26e8d3d19d2008409e8d5b041e18c227bc03d03a10b4e674806d195a04f46ad84dd1a7a083c0108ce1009635fc087806f0f9220e47a88ce100da32b402584dd1a7a33a4010813d1ab6083c6bf810f00de0bbc67b87cb1ba616742f68d950dce362c21b82d309ed0bbe3e4817710721f2c191812703ba21d47a442d385a636540368cad19c235fc087844111cd0b4e0368cad19d2008426e8d3d027a356c1078ce1009635fc087806f0f9e38a43e58e0f05a60bbc1ed878b1a46011476f82ed06c90b4e6bf825d05de0f6c674806d195a04f46ad84dd1a7a083c0108ce10096043c03787cd102e0a2416942ef99d201b4656813d1ab6137469e820f0042338402582ef0b3a18c66bf810f00de1f2441c8f5085df35fc674806d195a04f46ad84dd1a7a083c0108ce10096043c03787c910720bbc26e8d3d00da32b41078ce1000e22f475c42ef80da32b4674802109ba34f409e8d5b041e3384025810f00de1f2441c87cb1ba6001c1778d950bee0a240ee832319ee1b9c6c584371e4a35ac2ea84410c6224e411e83571b6606f449942ef85de33a209ecce9027a0bbc6ca45a38bc62262177c4dd1a7a01b4656821300423384025810d113e22f209ec4dd1a7a01b4656813d1a4608140108ce100961a7426e8d3d00da32b409e8d23040a0084670804b0f961f243e68dd31c1e20e440b810d05123d447bc81dd0b3a366418f81bb0ba60bb44568d8b05de168a456c0070bee111431686bf05ae0f6c1b745a380da32b401080071e4a35ac2208d0d1b3504f667084dd1a7a0a240368cad021a082c11b85d70042012c03787cb0f923f6c7468d8b116204f227bcf251ad504f6456806d195a0084670804b1caa0254663803d03a60bb4185813d0982366226ec06d195a33840258007021a3a6c27b8d9509ba356c2d182311f0a36646d78ce91ef2348c2eb88c29ef3085c2e582fd1ef136be27b8d9509ba356c0368cad1e7a348c10b8dae9e7b01041ee4daf89ee365426e8d5b0462168c74d806d195a3384086804b1b5e1ffc7848073084e18d26d7c0071d3613dc6ca84dd1ab63e146cc85cb1e45137627b8d951d3601b46568ce1021a001c301804b04423e2c69180231e7a1f2c70784dd1b5e35ac17b85cd19d23c8e74c8f229e1f17347874f8b89ee365474d80070bae08b446144dd8baa36bc17b82f919d2366426e80431f1311042094f858ba608c44614f7f845a074a7bec6f105d536be0368cad0442008c086804b00de1f2c707800b1b3206ec2e68d6b088236ba7b7c5e3008a3dba27bc4f700da32b41128e9b1efa26327bdc065066e07f27bcc1bb0ffe3c240374ee98082178418881d29ca71b4c30d44f780da32b4670810d09ee01b465682251afe1b4c7294d19887e346274dc06d195a33840868e9b1dd213dc10086bf1ca7394c1008f7580da3d9c6564f5f8b823a627aac5e3008a105277fcf2108a53ba60038eb99b2a1b646cd4e9b800e180c03486ad03f5))))) (q (q (q (ReplayFast.packedGroup 6 0x28e736825b01461202865c06103f943267b1831a99d31aa42c083d119d21e32863c17b04f943167358ebd1b71430e171838ea183035c0c750bf8b5e16ac3a550bd85c60c6a842d085063542be1d190aea17700fc20a50b9803205ca85bc6f30b6d42d602b8cb4a1670ff423d50b1813e096a857c27b215b0bfc1c750ab8b0a0f5c3c650a98292061a853c6b70b6d429639c85b6a12b157484a50a384a6208a6d8c3b11b6142863e283dea13f15cc0c7509d81a23a3a84dc3a901a209fa84cc3cf071d425e1298644a12b0ff4721509382aa15cc0c650918a8211ea847c3a3029203440c3508d838a091a845c25509b542267b181d1006e114a843c1c50b6d42161c48280a10718fc1c7508182f60c4a83fc6a10d4a16da83ec1bd048d41ee2bd8492a0f30e8c0e59077849e09ea351c6a30d4e16da399c7530e65074e2b081d2913f082c44f50018bda400241ac39510693d361068f4c9c0b08b470248cf8856233a710c42b1c413b4e0218ed29f2f177c7cb4cad878232b2677c45b19dd13ce2b584f29e5717a479550758b7a3faa813c5cb204d3f960108fe49ccb042c732444b8baa112a43ac3a310e9121621d848498a308646284fd180be3f427a8c0531ea1419e2ba90668d3b0ef434e50738aee3d72831c57720a5401e2ab8e8e9e3b00bc78e4cc98bfe401a2a8c55119913dae2188f6a815700b40554d19808634627bfc5d71efd22f610688bca06b160c8314f798bba40d2745c5df1d153d8e0228f629a2b159c7bc444f889e345243ec06910f93b7e0228edea0e30f0c6d088cd0aea419c0c68727029e1422837c3d50d6e07ac6e1506d8a9a125c2c641d39fbe17740e98147828e061a835c57511823684466818f20d30a346fe506787861dea768c1e71da11a762b8869c9f2f10342b28f96a0cb15d46d088cd031a0c9c3bd506387a6040c0cd50618c0a13fc2124cef99de11f282fc2e1109541760f586a71b85416e3cb8788a0b31eac0ba5057874603146db8539030d41565c285469a2f05a468b50538aae166a828c56f0ea61634399886d0d1a368475880d5031d413e22d85630cfe1202826c58b1ca339443bd44f38a1a13ca26dc3cd09b5412e2c283d70ee541263548282a08f0e241be81bd04f5212e15082a50136212a759c0611d65411681e8492a087010c3b58932a083161c0d7503f8f8e063a81ec0631d7940ee1ea86ab0f0d40e609f8ea8a06f3ad461a4cb587ae32d281ac03d04ea0752819c47108ea151a818c22917bd40be2ec8fec9e73013c79c4f0f9ba6383c7874e8b80863a2a795c5bb1e5540b601785cd07f140ae2ae845b1cc538ae02c8e2aa05313e43a4502785fa06ea812c4c320470bf453f50218b7e10bc4334dcd8b9a373280fc05d011140762e6802f203937360178dcca03b02ac17e8e7aa03700bc2e681b8a03307a414f4dcd87ee37340dc501789220a7a80ac7d31ecd404e08e8492a02308c47464dab9b56391a807c03d003540360868072a017013c43344d989b23802804c5bf07ed401e31d877f0dae1af26f0cde10ec13f7e01e90068c5f174431747bb8f763f7a803c5dd04ea07423fcc5cd005e1fe40dc4227844e3d9a802c20500e5400e2ba818e8c3b18741fb50018b76084c30b4da39b460f7a226c06908993ffe7af8fcf9f9e0b527fec28914b13f661458fd91f052ade1958ab69ff300bc2e68ff909993fee04a888380a6220a7fccdcd07ed18be36d862e9fef12441504ff585f2296a7f9c0f502453fc62fe862e925709e4343480f8aea203a44fc04f113e3e0a48bc91712562464158893a92570ab415d8920922f245c49582c7124d3d7e10c8f5e9fdf1b4c0024fed8c763a7a7f5c5eb0c313fa60e482789fcf16c43444a7b864a29ea225c44b0c653f96026806e815b025408580ac9fc7134c18d4fdd8922048a732c46d1cc9225e44b8e1307ed3f3e70788149f9b15bc7c64fcb8bfa07ea5acc28b0be2013c16a8b5903c12c063f68b009f8f13e41a64e19851638627e2c3b507bd3cfe10c8f3f1c8d20ae2af83a710553dbe30480691edd3f0e28889449f83198c33785b69f7f176c2ec84de906b153c6d88760903f207c41a4fbb8eb619042a34fb782c2059c00d4fb584aa0a927d9c66d0cc216da7d6c70f0e2a16da7d3c5b30b561c827d1c1e71da209141c486d905413e6622d847b1f2f177c26784131f2b03340c34f8f8a8214f42844f8d831e1fc63f8858a9f17079c1514f858d121b7a7bcc3ad0edd356e2b38d5a9eeb3bf418942a78d760a8e1538385054520be07a86ad054916262a68589105d3d260f3834e9e8339d425c4f3d8f2a3cce3558f3281cf039c1504f3387aa1dc2792c4b5026d3c8e1d08dd49d730f9443e834a9d371a4c6fec3c30aea1df26d7c46301490b4e2ec82d30d09366e2d98f409b3307a40f883709b2b1bcc25c4d8b81aa37f26bfc5810f1135ae2f085dd0a09356e1d68dd49a7b154c4174d238d5a03d42494d1f88c603b40524cf783e23b42674c7390e7e338e33886650b6d33861db877a99930e64381875e98ab06f41708312907f0eac41f40c181823152663c24f01ea1aec1ea82a4995b1a4c3be4c55816a006a4adc1bd047924e616f83169267176c20948c783da0d2241fc559107d230e30181f891631aac1ea82a100c20a92456c8cd0ef9229e17288998962) (ReplayFast.packedGroup 6 0x23548338dfd0e4e1a3407350f586d60f0c2ba9003031a03540a78f49a462136a3bfc18b029e3d24768877f21e948c61c48ed0a45f1ab47c54d97852e365a916c2e5071d48ae3cb8174a453368446684dd0712362a913c5d704f9489681a8e8123e1488e1d883dea4430f1c9104d8b8786362a910c24f2441424e1dd9092a44345cc35d8dc29eef01147bb521f8ba61c7290ec3c707d5486e0098017010d486613f827b1dc700f4771470b8432085c6484707807a00ec18945a18e1616843834df187a637c2853c6b1214d4526906914901a5485e0bd90d4a1cb0f4c6f791f103d6439290ac5ff0545484e01a823ca42305ec7ef8318a41f05ec8dc520d802a003c0694d5f8e92357a905c79302e948262ba83c30319481e1d387170abe1412832c3c320c9400e1e19002a40b476401b8312a1ef1aec87b52038d5a3d72864c3a50292432427352018b0a040c8ffc45b0d76124a8fec255017631d28fdc0d3030d47e62eb85d3063147c608191f0a3ef040c35691eea3eb04fc79251f38d1a035415151f18d5a0a8a8f7cdd1054547b62da85b10e9547ae28f84ad1bcb0ff46f251e982ca33da8f3c5d90d054796303874a91af235c3be51cf8efe473a8f1c2551b5d47862998f26a3bf07c467b805f0545472640c91c8a3bb118473151db874a42a40a491b88faf37f41e185750fad475e36d8627224a475a8ecc313236e07428ebc5b723ab188436f51d3874a430c15081eb0b6d47460f582a29ee71d6c7b951cf852a0d2a8e6c6b30d7216da8bdc55d07fa137a124c8cd22f61d4c1dd81791b422334801832901aa20a412482a482bf05940af801aa39707f4032829ea3930a8c7da81f100350ca61de857520ce0ca40c650c38eb2430a8e3c03b007a0c620fec2a5053e180c0fe4d97813e365a8e2ccb510e6105c8d951c3a16a02227cac565074a3e5231bc6ed0c6e1c6a883c3d702d2441a8e0c4ad09ce138c28f8ecaa37f12d42a35123874a051489151bd8e2e3afa8ddc49308c221aa8dcd1b709ee0c4a26ec5750786368446684dca36f0c4c2f08316904f065441351b588c21a228d9c06702e5231e1e788c6a1330b7c84c508782923afc18c82e3210d46c64438614a35f0c542ee90dea35b08fc123805b03fd433e867838ea357158c3398504a35317746e251a782861ec28d2c143062d468e2ae847aa34318143a3519f879644328ccc3cb0f2e0faa720c3cb233102862a280a108c239028cec5df08f5466e2a1853909c146663cb910ca2bf17dc8af519782ca057c754519587aa1ea28c9c8951111464602b805b053d463e1c4830304f546361d1827d0622061a8c5c3a3062209d40c35189854a3fb414f47cf8f9e0faa8c3c755215d46163ce86751ab5460e1d181c9227d460630186bca2ff16043b887730d5e429288ec727029e44728bec0b9014934ae1108225041634aa8bdc68d1bf945e667190dda1ba16da88dc3c30aea446c6fe517785c61d1a655ccab043231fa8bac7590eb616da8b9c6bb0996181c868517182f609e26cfc3c31b3d45be644820d195545b616f8348a16b016485a516b9cd60e3a8b4c033010d459e3d88e72a2cb2d941118b6ca2c718842db5161821a32328afc5f90f1945767358ebd04fd456e38d831aa26f44dc644508f8ac2423a8acc5f90e8d455e0088104a2ab12e42a351538ae60f0c34e8155223543061df90c0a2a30c041c7514f874607240a28312a28f032c8a34d9f849e0a7c6e180d50d1a367c801514d8bfa0a828a5c0591c6645260098172a28f0e8c0bd80b921b60c4a797c05b1e5d430634990c11b3f367c6fe48c782ca231a8a2c107035d450e1278deea2830f4c6da50798ce241e26f7c3d31bdd44fe0658278a1531584854513d8af60f443a0912ca2773aa46d7513981a243a289bcc7f040e32aa89ac58507ae01b2899c389063544c61ca875ea25f1d043c6512d8d521e326f7c6ad1bdd428634690a0a257158c7475129837a09f2893c5051f5a449612b90dca247070c18950eb87aa1adc1508607215501b6875806d215544863b18318a21b1aa4886511f8b023d723bac6730ee9428606a8f5c91af428446b505f87060e2482f511da0ce446e6cf818c89bb419c26e818ca233160c35681031eb9445e0f98dc2a2230edc8884d8b9bfa362c8014de98d7637a288ac75b04a60e3a889c68d01aa3d62860c5752181444646088cb221f419485050d781a2435a886c5810ee11ec607f87b0a2170efc0c7481982022062884c2e11b6903de07e80f6a20f1d041a64f1f874a0b8409f8137062e3c7c258871a9f2b05147ca509f81ae0efc84f51059d7a003c75d510389c6440637d875ea1030e8c1359080a1ff01940fd50fd8c4a114a87dc71b062d43e609f8145003543de2c0845b0aca393a87ac389054142ce2ae90b2a1e70ff423f50f18df63afe1d28ebea1df18ec13d50ed87460e241808278a1d709dc6fb8061196901b60368df700ca066a874c5651d1d439e1e885810ee543961c4837f2199438e1c4837f062903de07b801aa1c30b8c37c47bb8f7602aa86fc315062e01040e84de987aa37a286ec4610c89436e170801aa1b315741fe909109bd435e2b28186a1ab3f7c18d50a58e7e4292869c1e901fa0a8a868c2a121960a92867c45d08be096a727c7571c9e151c30286f309fe1d2a866ced9071d)) (q (ReplayFast.packedGroup 6 0x1264548485b85560abc486484f8a9e15342a58b46909b1434590440780da0e943cb86a90b021d5c2c382df07a20e3c3c687390e7e101c8548549109a445442d484d8b021aa424985810eae15841d283d105be0e3c854809d0d521e342a08461214a096c38c8f8b2191152608e81ae880f22fc2a485810d521e3c1e8878d080e1cfc39c83a50eae0b7c1c7806d0f2e213409f91c9109e096c8528ce30396431a427c8bf080e0f442c086a90f2e1e3c036884d027e1e3439c913d09721184427484d8a921604354858707a21e3439f8739074a1d5c16f838f11320da419c82a3109a445467190a5039609f451bc0c5035d15262318548909b096c2d6884c917f0e943ab83d105be0e3c3c7840700da1e5c2c38a37117e06bc0789038946f0e943ab83d105be0e3c04f85870d5216043c68739113228dc19d81af148b03140788a39830e006c29a8136917f01b43cb8587117e1aa42c083d10f1a1ce489e85870f2e1e3c03683a50eae0b7c1c78407146e04fc25c809f04b60284427c17f109d28de16f83a511320da442685ad117e42c2426c1d122b5101e03683a50f2e161c0a284070a9214dc0c380bf035d152635485810925101e354858107a21e3439f8739080e338c0e480cb04f9101e03687970b0e3f5c89e85870f1e0e94354858107a21e3416f8145113214941b4873f0e721d5c3cb85491e3e26944f98573219a101c87e4573857e0ab44c04549a27a161c3c783a50d5216041e8878d05be051444c83690e72004c25c8757071e01b43cb88bf01aa004412d80a1109e152442689ed135e15cc4b748bf81ea06ba2b9c573077e3e32426c4f30fcf1f9c51c82ad146d1f9e15982bf148913ce2b783b51f1901e62c3914480db13cc42688bf00f21e5c3f3806d0d5242ac1d28cb50a0e06748a590b51e4e06f48a3406d8b020f5c6f4806d12b637a40ce90309e3f287c2878a0091330c5c37690fa8fcf13cc42688bf00f21aa4855878f032247d485f8f1f0f6101e62c083d70d5242ac1d28de900da06743cb837300f206f40a48873196a141c87282412386471420c87e690e706443d882e1113101e62c083d71bd201b435490ab033a0e943cb8373037a21cc65a90e50482470c8e280790dbd439631583e490e706f41d283d70d5242ac3cb858121ca09048af86db251e411c37987b1027e1bb44398136a1cb0e9435490ab04761b7c3d8807905c24a4a45fc84d09e60e943ab83d70d5242ac3c782df0e721cfc45f838f222a03fc42d90e5207243ee8db90faa1cb13cc6f4819d0f2e0da4818c9f31ec2237c15988da9ec30ae4165898090b70e940a490a904d60c6c38c85b6909b13cc35490ab074a05140e48147019609e41c4831b00f209f2279c3a50eae1aa4855879709e6040c81a885b0a0e22fc85f8f610d52040c81a90ab07ae1d5c8f89225054a213487283890dda0c5a7b0d0351ec243948f890d305c61bb4818884d0635216e35484f3206a42ac3c7928d05be1ce419d885a917f1aa42c088bea52704fc18d5291858a0ae41658a58a5174a2494588dea3eb1ec417091f4a51f0e943d8813f226513ce0ce84f3251223ca899c78f0d52189c36d85b70e36118489986449c9b18ac726528985720b144ca5287893e12644fc44f3874a1d5c1eb86a921561e3c27982df0e720e3c944903504aa0cec42d815e917f32d445f815e90b70e940a29123236e0c5c8ed871a89e71aa48558727074a06743c787972512480481a928d0a0e42e48a490a9250e216c279528da06a1aa48558013001e141c0b95289833a1e5c94450b9802a42e2793c6a90b0238ac7938186a5170ab4159890a89e7053c4f58fb709e627b248cc2b505562462944c99b135e0abc4725287933627d469e89e89b1723346d0824f079a362a942c45b019238e2941c44d06a54a062af8e610edd49fe0f986b9054536fe6df8760a4fb159c048527b8bc21c7293cc785067d455e0c1847b1d7544fe02b915701111c8e2f08722a1af06fc89f43418682435a93bc019002e041285bd0b70a8d49d61bd876ea1af04c4175c6f505d50c762ec872283cb0ea486b415782ae0c740f241478ac20ea40658146a4e7061c7748278a4e3081c64f5229879a48a2004c0090fed49be020827890ff21fc0ef526d872a1d82935c467165549a601f8ebaa4cf12cc2a352658ac2398a931c57f22ce05ec25a81370716151a741c6051d05498633b909aa44716ac2ee91aca23b004400c814c903f032c0c342a981aa0aa21d8c3cd03ce0f0c2ba8ed1223a0d2a196cdc50c76490a16dc2db0762488c40f832ca4a706fc929525f87560e3a92ec5df0e41496e0e0823ea2c7189c8b152598bba1a0292ac3d10b024954357878ca4af1bc438e52558b0216dc85286b50f19494e0678278a4a31bdc25a82eaa49f0d5c9114d9f83ce0f346cf524d83ce0f346e148d7876e235a925c4b70df149260bb8117023231aa651ccdb021a328a0bbccc10226328a0aec75905d20e3a0accda1119a362a004c17702ba00240ac52478dfe3e7a922c1bf019e09f2921c5ab0d7949062f681e2a47f18ac37242a9829e1c9c34682a8a25f0f44897523d878a0dac1f5523b8bf616da91cc5630ce63a3a91bc78f209148d63c983a107d548ce3768fa70e8d48c635d82a0a39f079c26d82a321eb0e248e740e7879a079c1b590f50fea) (q (ReplayFast.packedGroup 6 0xe8c8c7504d874e3f467d685049dfb15b48264d2b83a23bf2640cd2b1fa208341118c809fa334ac643820919213dd62b1847a9c3f0b8470f4f6d8cda19cc20a4e1f87160b8c8aa4cfd8ace19d43398ebb030d23e62c38f2111f1240e1d290db21f20c5a47cc8f9074a10642c389030dbe114c70f85db082a3cdc3318479030e04fc51e83e30b6e20645904a3d835e040c2a4490391f2105c20c8063091e122403685870db618947d58a3d120531de67e8c85040631da67ec217041633f27a0c56508f528f63ce86db074a067c1f483e31e8239ac51e4f41874a3db477e813f21f2206404f8b2121b93bf68ec8efd0631240e1d287a51206159c282813f030e3eb484b915691f3161c7908f95028a0e9447c86df08a63d5451d85db030e159c7a083e91eea0c627a0c145074a3e5447c86df08a628ec0c385671dcf01b42c387a491f3161c0368489091e105c1d280130db6240c3ce819f07d223e45278f810ecd240e3d290e50ace3d0428248f9882e004c7e88a4d0c4a1b6c7ca8145003a0e9420c842701aa01b43ce819f07d20f8c4278767050a44942db82e321862264149834d11f623e464e8d471ae63b9c69648fb9f9a0f0c1dd89e491f323e447d82c1120623fc4848571077a1cb482650e58f4a3ad42b385469fc7052c0e18fe321c944ce38891d6a203385418c50fd892a252a872c14b0386011a864c7110b6d431e7e684f3077e26ba85dc0c3003542d63f884249bbf0b846ef4fe78d12006c38c814309cd1fc62d58fe6831715bc3f8818aa15b3a0415150858e221f427ebc0611e4d25362a7854d12993e167b184e10622137a694c45307fa100c34447678022003c08244d189a21d9a65bcd53191e34a41098cb6949318ac5248453030a3d541b482469e4f16040c28ef707a21e32761c5db081928ee2ed90ba8fcf1f9c51d4eb388da2b2271ec05d006e022a69bc56f0fe20632183c3072159346e3ab82df1c792d1e0c881369223127c24a8910964b2c945a38207043e32125a3cc77042633f2592cd1b194a081469a4af7874600fc0219084949b287c2868a16949717a430b4a47845e1494229491987120dfc18d484d909a2c9234cc4250b6612e22b9c4ff012d0ebe02f806122d901b62c083af0ac20e9485481490f1e1aa42c3806d1eba2d1c05f80c50166124c2a084610d3215cc42dc43f088a216a2b9c529084213e427d85730f19216e27386df0e321a2234cc4e109c61a642ef8f848f03153c8984573870604dc00d4549a516216a036c3af074a42a403687970b0e1522203c54108b649a427043af8ae616043548b47092614dc23187970f1e101c57b89190b0e3c842308f5d00da0e943c083551a6e061c5268121030a096c52482450c42189c2db82e321860ebc4f983a506aa0c5c37d8899109e291c4bc8f1f0ade3e3c0a7818d0fe636846d2883122623c9c4d34a47909e292c2b78a470b162b6c4378da5226226f248cc3a5018a34dc0c347818d5215cc5a385810926118c69b86a90f2e101c2b98b4715ee1604249853700da0e940c380bf0f020f5426582a303d23b0c28381708f031aa42c08573168e124c29b83a5030e048405f87970f1e101c57b85871e423d740368185149227cc2c0849308c2118c12d81850b0e3c8442783a50eae24644bc875d1e3e15bc1da8fc307061e047c7814f031a1fcc6d08da510620f7c7938eb29f870e946fbd0db071d24664278a4b0ade291c1da858b15b621dc3e283df0726246257bc3730b02124c2318537074a34dc0c380c515ed34de87c805d02f6048a57bc3a50b02061c8dc80bf07060b84171878d00361814210874a949b0f542658a4d05492bbe410858c92af255c560c41712a73f0c4a949578b0e255a55ccf5d074a124c29b8463030e293c0694a5d821a044464e4919872a2b0242dcab91232216c52e4ab9957229b4160892695b70a341448d36949f1c1c8e38efd0bb2174c36f475d8836108478f45738ae61d74522c677227128f686191788ebb15cc03687970b0e1d7466381ae8ebb1e3c427857301aa101c03683a50f2e1aa42c08b47018a03c4076811f15b60dcc6fb8383070a0ebc8a7827f0c8e43e45228317029e05c437d841713e628f42b78d41031a1fcc6d2875d149e0acc4c84a4f95ee12545774a3d92ca28f41598835149d37de1d2878d21f222641c482e12306006a56dc1bd225236e436d83851bee0902526c3891131291e7e684f3077e0eec56d4a3b947629341558a468ae715cc1ea83af0706035403683a50f1e1e5c5a3811d01e203b47eb8565206343e40c34fd793e643e442783a5149615bc0c787f31b4236944188f271d660f7c1aa89a722020c5a793c393055a0f7c1aa83170df61d7c4de4eb3872a269a525ca4b055a25a2524c62b04823d5422948fb91f612645244d418ade0ed481f4b21874a16d485890c2963b2c842888b1c947b0d6c52848f9947a126447c4cb79a52355465b8d471aa635042f888ce8ae71aa42c0878d074a101c3c78797168e03d407880ed023e3acc87c86051e4e2264170801b13e63f5c8188573132940e66d1818ea0630ab41598a669faf070c11e4f8d877e3f32793c6a90b021e3475983a50eae1e3c3cb83731e4e0b8c17f913304813c9e1d2838f216216d42d6863f0e361b7c11b831a968f01b43cb904095cf127c24c8ae6917f) (ReplayFast.packedGroup 6 0x1a243b183a71eda3d5402190bd1f6543461d3850495df2bbc46a4e519ca21632456c8ad10d942d62b68ce083f7230c0fd83cf02ca39ca81ec3a50306387c9074fd1830a345c43e4cfd8b0e01b43d283a70142159c2a48def054640d41c4825500ca43e49078186991f013c4344aa38a9a152c50348ff874a161c036819f0f4a159c28288ff148f1a943508fac91ff02842c1806d0b0e067c3d2856711fe1b7a4acc0190026034a47fc49308c217ec82648738b0e3a723e8c2e30fa10ee66fe877d11fa0ee447f47f18fe21e92435c5670a09028624880a08fe3159c7e84407876e1cca050c0a1148e161c2038cfd00da1e944398101078e093c150907907463e8c86187f104ea451a3f8c6df0bfa45e2331c54f0a9a2a8a203ca47014201b42c3895910e61b7c7d184070e2e19cc64744079f460e9407d81010dbe1e941f184070fe219bc331886b1f2a116c20c848f1f82240c3ac84d08fe31fc475d8707007a091c86844079f4615840a483a5080e2c84765919b09c2398c258801b1f2a42d2439c0a110e640f47d14959814221cc52386db220a116c2ae8e8f2346026c20589590202436c481913323b525662479044926f44942a7890712b224dc8a98962a24b23ec48251058b0e01b405086db240e1e941f1839d148e441489281491f4647e46478ebb0e221c1c2db8389229943461c482df21a144160508873220a3e8a8abd0db234942a60c282448287004c170814323b13e8e1d290a890e7291c0508fa30b0e01b443986df033e43ee3d283a70e2e4844854487390e6091a862c28b1359421616f81fe9f47161c03680a10db6481c7a3c19f0f4921ce0e191a710e5291e2c38a471d3921ae294902b0eb221aa79ac43918a139362588dde9ae70b8c8424d47886635822c4c8e911ee239c47a856d092a162446e4b2188a634a4202875b0c7e37da523c0a11642291a67ec675240d2c860a4814710e5291e050806d0b0e065c1f481031642291c1d290a90ac205241f487a5240e1c5c8e08fb308323d1a523c7a5074a42a40a492070e2e33f401f84e491f345941108225181902860508a451a8e291c1f483e30f3a02841d180631cd6430c47c918301f641e438d890291f3161c52383e301420e8c6a388f907d2018c73590c30a5615cc8ae90c50db6338c6a9841f1e3d354e1bb88bf1ada32746b084331531351e0cf8a469a5b17ec3194a478b0e291c0d74a4fa50e254a523c0ff01f2161c47c80a100da1e9433a8eb5074606442b38505149e43e484b80cb0f6204dc25a8a46929f17743444947929e12544a34c8fa38e3aea51cc3a521f2436c51c4b1d8866275a55bc2450dbe1fc40ff49118c123f0245fc911117e243a527c3a7035e159c07c9030947b12dc87d45739c2a103472b85df06310dde1bb8221044632921bbcc8f044a354a0c7cab7193a044c65e40a191f2161c527895301421e740d78b1d02064a22050c8f9149e3c7c2b98a3d074a161c03687a507c6067c0508f9508b615948ad86df048a107c7e0878521850286527858700da1e940cf89790ade0f8c47c8953147a15cc06a9287109e1634436886f1b423694801818f146a0ddc1dd87610c8e02844f24a4f8ae628f42c388f900da293c7ca845b0aca456c36f82450ce619bc331893300c21e946f183e3033e3af43c291d2949f15cc51e83a50b0e293c3ce8567035e040c07c80ff21f2061c75d81c32246091c11e82df18d318840ff4a4f947a0e942c3857300da1e941f1819f149e1b6c3f88245048e01843c281c3038a1a243ad838f1bee0b7c07d81fe949f161c2b983a5149e28f447c852b0dbe39346348c9d1ac232f46b7846d04ca044c48e40a18dbe189c31082df075e02847d181e71a570f941a540a1874a2c842db80a1020a027c3224a3d8ae623e406a806d0b0e32dc51e8953250e34ac3ce81af163a040c9454d2b874a161c3d2884f033e25e42b7858d10da21bc6d08da52006063c51a837707761d8432386df0b660b7c4f24cb7874a3e5422d856522b61b7c339866f126634ac0bd8de2947b161c2b988f90a5601b465b879d147932de1d286bf0b0e1e941f18a4f1a8e1b6c3f88ec31ae646bc1c482df21a2432c6348cb71a5a35c4145820914ed35ce2ec8f350d11293e5278eba9a8f31a46a38d6f193a32f411082650226242a634cab721f916ce573863321be16cc38d4ae78ba6175c18a4ab78232045c6344573a2ae0db42c3806d0f4a0e9c2b381af01fe3ad40cb80f921f2061c0818b2103220da447c852b0912291c20f8573030a498c7d981c31f2a2adc58e928912ad2ade5738d73000a35c46968d6f19e6098c1458ab695cf2b9c87ed0fd12892b9e24c8ae7093e0abc564515787d2455a69ac20b044a34d28adc6db08f6175420951578b0e01b43d28eb522ae0dcc2c382df0ace06bc0c88103032e15cc94151578b0e3ad403687a511f20e9c523c56700c621ec04b86df0d3204bc0098cfc91f301b42c388f90c56291c0de86df048e19d41b687a4a1cb153c858c54b1431291e47c862b0dbe161c20c8a47073a0db412290e50cc63f048aa90c3052642c28aac3c5078e0612872c36d048e3d5477f4a478b0e01b447c862b0dbe12242478417148e1e947b68efe948f070c123824106da291c3d28043074e1da43b18e1f06352bde0228af6948729e47c68a42a12f)))) (q (q (ReplayFast.packedGroup 6 0x3d0489c8f210292134c2048e9d0632421c0e843b987d20e94285858707720b7c79081491d7e46dc86443b98d1a10f44a683b8887b0e9434683e3087a230c0ff908d002a16dc861907d04b510f664082450cc610f21dcc5890b1621b446683b911ed10f651f856f0b1621b44668dfd087a290a3aec0d71f1916262b6856f121115a606b910a887b035c53c40a18b0e03940518e9d087a02840d783e30ad2091c8468245074a478476086df06ee3c843048fa302920c0c8e084e7087e14a2181c7110606420c2db456981ca161c0d783e30f3a0e940518e9d087a028436f8f211f4605247ef921106261bec2ec871107120b7c1528185190215a418885288ad3191c285806d0832147c6718fc110b6198c2b4858b10de369473f8a8d14822ad48a98aaa887b028c05084450bf603942c3843c8ae70434085811118cd10f674e83771d824784295852920f640ac0a4846123f2432477f43d987b20e3a1bbc53f0a8a124a051c377014621cc2b986ad07d241f421e4573814621cc1f4837720fa0284758843d889a34d21bbc0a301ca02842c386d90db647842fd81af07d20f8c1bb857302f610f22b9d12904fa072c319443d874647e40c38a5d1bb2420486143778b0e039405180a10db247842fd81af07c60fa41d186db0836189452e8dd906ee430a201c119022e31921bbc251229e42048c68902862315ec8dd425980ce10920fdc66d0cc21d8c90890e1048a034e30485b6814701b42c380a301a61b5c90387a5073a1ab436c86d707c615840a48fa31cda430c12c81fb08b63d04204907e83f707ec90684ad11710966229840320fd07ee27184e10e3200fc20840d38622028c7d181490ac2028476084e309c21c64765803f08221b7c22d80d320f63c7a069c0a1062203942c381af0f3a028c7d181490ac20e941f1806d03f6182c36d85fb23f218cc6ec8ebf06261c1c388822d0b6e0a8c3ad84610c8a0964731849301a6342c2b491a306960fb41bb893715b623f4498892922a624921bbc3770a9e10f424f87d0887b295459b8b4122a62c521bbc58b10e220341bb849f08790dde5298aed01ae23ea188c0e50b0e06bc3ce80a31f460e941f181fb0142106420d83110dbe2c842298d2908f202747da875b071e0b7c55b81851a690c460a486db23f218ac6ec91da81470c4435086a50d5a1b6436b868d03f60394050806d0b0e06bc1f1879d014615cc427837712f228cc52783c30e6515ce1d2845b0aca3e6423d8e8f0b463bd21bbc377074a15cc73690c30b6e423445f87d1122915ce0c78588814707ec0728587074a06bc1f183110d421ab436c86d708a612342438417149a0ddc2b9856501460ffc861907e8ae7292481e818f12290c460fd8311014229342bd80e50b0e41ec3ae8463035e43e43ce8ab886bf41ec212431190e61e741ce83db062202840fd86bf07c61b7c1af8573048a423443e857b20f63d748da457383f632dc2b98d5286bf161c1bb91e105da109c20d84530bb616cc0c3818f028a43e420a8fb508ca24541228185063e0d7c2518cd51ae20a34496435f86ee2154714835f10ae206c4288fdb19a635541468eaa8b6711e451d4311814217ec36d91e103f603942c381af074a1e741f183110b66189c6ec8c8502f60c5c55c8f990af6483443d4c859d1e063c87e89231ade099465e45b3874a17ec0fd85b30c660b7c8fc85d71ba205ec0c78dee86230e942fd91e1082e106c312862b190a37446ec90df241e061c0c783111bdf31dc48a4dd987120b8c86e4c85874a0b7c86f920f1bb2061c767834c840b087c1028d2e90e7039482043c98a9a152c54e41fb90e603961e486d9190a028435686a501ca41f40fd8d359902263a642c3c90dae1a84352806d0b0e0fa43d2856720992bde57b840e94bb16dc12991788793067c1e447d194ba335228ccd35194a083464243c981ca160c2c3806d0f4a028424984610cea14dc86886750dbe17ec7d640e5814201b42c380e50fa214646f786d7240e0f243d24def814214643e885871bde0f261e48e7309f614a26f7c0a10a321f44072806d0b0e3ad43d292070db637bc76a4effa202139a76ac7a5240e14a427d841f084239cc76a824521f537be2c1849308c6481c330855f0e2e37ba67ec5ab08491466050858301ca1f4428c806d0b0e3d1a28cd2070e2e157c33986d70926150428c88fe8fa30394050806d0b0e1f4247fc5410a6e138a3e8c58311fe0e743ce83c907d233f428f885b0d421a9435686d91ce61f4473985af211a165c0a181fb1c6e46ca42dcf5d0926150429b846108c6111420d843f10b61b7c0a58fe699fb160c1e48e7307d21e741ce8eff092633f423086db1a513bfe36c86ad0d4a1a842298403082e1f463e8871120fd1f4677f82450b6e09dc3e84eff8286437c16f91b299fb160c36f84190926189422085410a6e118486484de91ff160c3d292070e2e157c36b84930a820524271843f09cd03960cf858700da028447f8eff0dae160c24985410f4a1d8c67e860900d203947d983e521c133f67b688ff0dae1b6c1228cfc9edb02842c183e911fe1b5c2c3806d1dfe124c23184610a8a14dc36d87a50ec637be1d385831eba3db46f782a3206a0e245f1806921f20c6a7b6cfd104b642641b982410612070c8fd4eff8dae160c24984611eba1b6c20c8eff0bb6) (ReplayFast.packedGroup 6 0x21fc41c8ea715de2ea2049c22b046a0214100887f1512221c6e98fdb006e0e1c1c581db0696214c3008093175e03745fa84430c02151429f80f3092503761b18bf915b60dda049c60117fe01647158df31f6e10740c480930112041c0748b97051a0372429c38b070e08ac11a81db069600dc3ad87590a72150c55c85b717ea17840e28c0101562ebc715812b09f6397a0edc75b0a8a14fc29c86051e523a0c55c8bf90bba17845fa8bf717fa26b46004085840208ac11a887f1512221c6e988390eb615143ac853f0a721d5c00081db0c0a3ca428383e51d062ae43a780850bc20c7c4298bf917ea3cc46004853917a077c1428853173e2e6c7988ba6964313f43a241db87160e1c115823506960e340ed8b1589220a84577c11f10b9076e5778201045608d443f8839071a0e1c14f81db162a22f45d4832517312c565cb8bf7022226c404288de83b7076c5904aef87160e1c11582350696080443f88390eb60e343ac8aef053e2c5459088bd05162e943008ab90b6e2e6c2ee8dc91746119c5ce4b218eb61d645cb828d17fe180455c85b717ea17746e48bfd08ce2fda58ac20103be2b745cb808517ee04444924aef87160e1c115823506960e3458a8ff715de2b7258ac28507160e1c115823506962c4c577c08510b903ce20f80f295b7111c27d80f290ff221441e823504560804544887e95731d6c3ac85e30b6d26b62e184bd08ce0fca43fc239045608d43ad85450a7e14e45558c1d10fe31247418f290b7217742f08c371886311c25e83f308ce30aa43fc239045608d45fd8c0d04021d6c3ac838707161c9c2f9832506962ad42db85b90bba17846218c470dd221fc62289ad156f0a242488ba0935b2fec192838d070e124414f89ac90ff0a2c31c887e956b2fec192838d070e180415090c518892aae5fd8c0d0eb60e342a287590a7e0e1c29c838b0bc6110c74185b718920d2c3008325054231141458adc95131d6c3ac86190bc616dc30088af8c3639243698c2e8c3318645f98c070bda2a2445d46198eb61d6445785b70bce180430c8e49184118662df8618915f17742f085a70bda2ff460086cf115d169e2d38ddd189d2a263698c0894af1b4c6184a5597f222f45cf461d8b7e16f461144a988ce171430e84a88117016c117808a9493014c10682891491172624b865110b50c0625e85c90e1105b6180816c949f17b430c4a498bda3a4a521c6930e65035e25080d71485291e1cd865310b5290e2b7854f207d29062b7885a947f116c70e4a3b86163b8a512c0591fa9253617b82f919d52526063847e913f007c44f4115822a354249bc01f0416343a49ac023200924c6027820b00e5225e2368029112e2112428cea30375206e2b68aef19c11fc63f88943092a25223f8c49f09322caa3f3ca15144a14444ff47cf8f9e088410b8d088f9f31ec10a8c928f0f15b47284589893a128449f43d9873e1f3a1e4c38507d50ee67df86810eb624d217fc2e3239a417a0e1c3a10f3a1dd20a1c3d50f0d030e3338822816719e43898504814701847e540a18b1202841d2814300da161c3d2856701661b6c36c8505240e0c34185819d0186061c062811d01460bfc11882a3077229340e142ff8bf614142e992070c66106c20b8a4d05fe0a8c63b87e70792206c86342ffa24e3f2a059c5890b0e01b43d280b3074a159c36b8a470a0902ce2c4858700da1e9475a80a102861b7c3b187f110a202cc05f83a5023a05ec0ce82ff0636090403490da85ff0da411482ff054639a41ec492989ce138c21f8eca9213083471048fd8056409a47dc0fb23c50ba6174924a91870f0c82848ad8aca3e62439c14f1511167e2f4859e90b7153c6f0485580ce3ae2428c6df074a0dcc16f92168fe3161c2c4806d0f4a028436f87630ace0e940a18123030e03c40768309028a198e1d290f921b60c6a202c4051c9a006a0a1c0a100da161c0a183a30cc61b5c35286a1034e1fc2331c0a10286031442886db0cc6159c8c690d090a302840a181a700da161c36f86750f49206e56d8980828701b42c381430dae1a943508663074e1e743f8480d876641aa3b4c56d115a162a0fdc4fb04b1050e05086630286159c1d38769074e1d8c36d8ec1024605ec0fd83170c0a0b8c7d941438cc602842b383a702861da607880ed023a40c20a1c6630142159c86886df0ba617ec6ec83a70286048c0bd91b9062618ac1168fad224e118483d8f1f0387070c4dd46638b123b9a181cc99085632920e1cadb199a0a2c66e414b87361d7a0a1c143038601b42c3858909121e9475a8f210ed2025c73184af0a5210647d9414380da161c05180a10dbe070c07680f10b0e0e740a186210c56189c2958529095a37643738ddf00361c1c7f14143873a028436f81c301da03c42c384451e4234b40a191f90296006a0e1c0a100da161c0e186db034e028a0e1c0a10dbe048c1bb806d0b0e3c843318245211a091c034860903860c0c3d286610ec6421a181c39d07c60c0c40691570035203604e8fb5210a0e3a331c0a10b0e1b7c091806d0b121e943b192108b13069c050443da22234f21dcd1e120f6107c230904c8187116c3398f750ac63a3c06186df0baa3e22072c56d0ade15ac52b40a38f4a481c79040a181ca161c0d780a10d421a9435686d90dae028c072806d0b0e1e741dc845b1f2a)) (q (ReplayFast.packedGroup 6 0x2adc19d8b751e262d7c27d849115f70e341c3875705422dc41458aff0e5a2bea55bc1df05162ada19dcbcb063e0cec7728b5e97971d5c81448078936021428380dd0bda080440386150b7a22745b9493796d210d45b548078da62da23fec42b16d11ee6302861d89f21d1224dc7b91072221406e85ed0a0e08043ac87550936187440381099572042407484391ca5187644e861d0bda293c30a843b08661b243fe48058b7e10cc7c9449b8f7220e4442880b1e1203742f685070402227424d8ab90212013c2dd85bd01d2313c21c8937087e3b2c5c64109900a10e408448058c022614617449b8a0e22743dc8839110a202c78488051ba60374100861d093610e42198c18893717b430b849b0da6306224dc5ed0c2e013c012900900e6126c433810d15e91ee602780dd04021ee421c8b41917a3e0c57acc2f09222e7244ec7590eaa201a3dcc5070eb21d54403820101ba1ee457a889d009e080406e87b91f0622f46108b1589222e6a57ac61d0402293a3dcc04f01ba17b428382011f061ee461786d302322bd4185830918b22eec2de80210fdb185c3f6893095eb013c7c185e30eb6151429f853915ea3a0c62d4af5809e3e0c45e8ba50eb21d547898bd100c62bd45c589371e12223483a927b18b12bd60278f79013631347139001025622345dd8f09004201ca403c30b24f5129e1f48eb481bb2c542838237010a2db45fd804f040230ac08c8af501ba1d543ab85f105163e0c3658da9100e0f6c3f784a70b0e1e946254af58a0e08dc5fd8c2b0eb60e343ac83870a720a7c5d083770512180455c85b7183a17746218e4308ce2bd258ac507046e02145b68b15164f2bf460e4b15884e2c9c58a4b378d8a3f62593ce150b462ae4283823717f602145b682010a72150c57c86011dbe0c2c1b4830909c613ec0b88529032241ca58acab90bc6141c11b8bfb0eb60e342a2853f070e14e41c58bcd1d0618041a98c490542311419590c495fb10b46154af984ba2ae40278601188a2be45c38275188630ac36281191fb12be655c8601188a097402781131fb21b2c6154adf8bae2b763ad875924752ade2488b70956b007c0108b789557178c3ac875510a521267888f9087db2ae42f1875b0a8a14fc29c8e830c020fb462d86c1000d0fb655c860107da2aac6268bff0b76013c43084270876168c3fe81e109a62eec4248c5895571b043638c2c951317ec122489d809e2234784859e90ff11b41fb485389a61c6a3fecc1b18761ee63008ab88b3f10cc78d4507810a09142fd8085048a175c8ba43238eaa1d5c2cc87a081e71cb460a8c0306462f52049c7590eae4562042c085012603cc79486051572077226bc4d70e3503ce0798085084e00dc29f854300ba141c28488b91f920dda283c0f30126021411a822b040201742138037071a15141c58543161a0224083811f014a006c092813703c2141c6128bf517022e6c2f58ffa8a0f10ac5e48bf718122e0c5ce80551c5e00a404a87b883c3178c68c40f3810a109c11a822b070e0e2c02c83e5069603cc27d8adb11720dda079c085012603cc0eec1dd183610ac61441dd885e10d460c40f3845608d4042842707ca024c1008ab90bce18040798bf9181630fc61d83250d920a2c0ef880710722274442859e81e708ac55c8601010a109c11a83e5012610d407941db95ae2bf41568b2681e70e341c382a107160d2c6198bf7181230bc19290c481d316f46184093847208ac5fd8085046a03a4049805d084e00dc7e48bfb181a2f34191838b070e0d241c6829f06ee1d6c3ac85390c022ae42db8c2b183a17747218c4308ce2b7a074c05d047208ac5fd8085084e00dc07488071de603cc0ed8ba100a6022408381211e5a2e1a0edc22b046a021421383e507160e1c1a5838d162903ce11c822b17f6024e145809281d308e41158bfb046a3034042842707ca312419285f304023d440ef8ba1051603762488c44810b08d4115823904020e1c1c5887f107202146068bfb01ba2f340748f29088e31241a58ab503f503a60428239040221fc41c8235181a08ac5fd80dd179a1d643ab80f317420a240298f5103ba3a9c2f3831f01d23122079c239045608d40428aab040221fc41c8c0d17f61d6c1c685450a7e0e1c29c8491054231142f8828b03be03cc1928e83189103ce6228c1d186e14e42a185dd0bc2310c62384df097a1b1436f8af881bb01541918f8303ba024e55b8c44810b21fc41c82350456080454488871ba6021404985ed117a037407980550ffa3e0c5cc8491182103ce5e28b93179603cc5ea875b0a8a14fc29c86051d062ae42ee85e1178e2f3c5e989ad1791037645e85ed01ba2f145c98f2917aa03ce19281df051612445e840dd8bda1ff47898f291829024e042822b178608d45f9838b070e0d24100887f1512222c7018fa5006e0e3429f8543012618143008c0305422ffc19380dd17f2142470540dd80ba111c56e828d1f922e5a049c0dd00ba1d6c3ac8ab90b6e2fd42f08c010126300c19386e90e6a13ac2778425088e2fe2049c7590eae1d3c79484eb012503763ac87570bce17ac3a38c0281272fe425e8516810b080411582351512221c6e980850bce17b44294085840221fc41c87590eae021404988bd03c2078c142831f01ba1814074c5070e9d037618f823501ba2bbc5cc40dd8402) (q (ReplayFast.packedGroup 6 0x84461885a5181202ac61786390d8217a47958887110a224c32e86df044621e437486ff18662a040e58e8281572b7c61586cf0b421d643ad86010b6e07340e58adf185616946048223042230c412e8c1901d2021430d8887110a22346e98f0901562ed432585ed0bd62fdc619844d00d23a041428bc91d2a167c08384e916d1192e6188c191ba602ac5da8c2b0b7e14e43aa85430e3e1eec61484df097a0fcc5538a7f0c96491a38fcc09185630c460c85bf0eaa30cc374871f1ba22fdc430832510f237243258a8c8e3f0e1c1c5834b069a01a455b45a595be30ac1088c31183216fc07480850b4a2fdc6e8806917c60c7c19c8bc918661ba42f5871f185e029c5ce86cf00a2184c442888d1f4a3c2439a84eb09de22e4614844716d20094112900c8e3f17ac37485bf0c723cac7cf88868b4b08446188c190e3e2b7c61585bf01d216944438dd3100a05ec5c145a58bda169238fcadf185617b42df80e9176a02ac6e988870b4b1b3c309421195be30ac60c80e9010a1d6c2a287590a7e14e42f08ee901a63a0c2db8bb50bce180461786c1113a30cc5fb85bf070e0e2c604834b04220c944248a8706c62da42238c288b4308b42d08b830c3a1694616461d8eb61d544a745a5983211b456145a195be30ac60c822d01d202147ef803d0e3e30b40e882ed0bc230c430e8309176a130c05585a5108622ac2d086510ca62b4a30ecadf1856021401e81d10bc230c42d58fdf185a30642df822d01d21d5457d8a6313221d643ab8a9d0c3a30ca54ed0750dd217ac4428a9d14c2192c43c4a9d8c9a21e2531cc31183214e43aa85431852137c25e8a9d14c6196455347bb8eb21d5c30e45a58b7e02ac3dd8dd30b4a3a4257dc22318112be63ad87550daa1a02561c26515a52abe5d0820d172d29ae3ad875524b1261661c8fdf20a922a6042875b0eb21d547ef85dd170e16dc30f868090ff02146278fdf17192016014887e8ffb388c5c4470997723f7c5bc4705841a088c5f9465f8eb21d5c30383390e8d141e2df86e90c26221c6e988a9100a0fcc382850716dd09a602082688c1f0a2c537422d810a151429c847d1fbe11ea074c42701d2071c116460d851629d20e3c0851df503a60e38adf01d230742d3cadf0bc6034c5fd80851ec6082c57c40e9838e10e421d80e9044a30642f18ab901a618045fb8c2f1572179c4c2804f110a20e45a0459d8c721b0432f40e9838e109c3ad85450a7e14e42dc860f01a63a0c5fb8c19010a0e1c1c58f770b4603a418584d30696302c61f84fd864a2a2a116c1c715be109c0428b6d16ce3d8c70a822d0c1e16ec3068b6f0cee2aba116c1c716ce178c0698b63157218045b8853f0a721d6c2a28e8316ea2b7c5b68b69084e168c25d8ab90bce02147bb82ed086a1b1c5b584d316e61ba438488a9110e083430a40df96e22d8c1c683870542083406f42278d9208340298fd8838f071c2158433084e021477d8b68838f021456f8afd16da109c77d40df851629aa06ecdd11f8e21f2042c08501ba08b406f86091572071c1138afd16d9089e21987fc838f2d9c60e84391831037e11380df09fa037406985dd0382071c2d3859c8b3f01342cf45bd8d9e30b22d3c1070a8a14e4089810d08f62e0c75d8b9c8b3b037406985dd01be13f4114822d040230ac6048c2d0d9e16f2113c5a701b9037e06e80df0bc2034a06fc4fd01ba08b42ce82270c122ae406f48578d9a185c443888d1ba63c2434d8bb3178e04647f240df81a616e410081190da2215c2518f6708ce3c2406f8c1c90af405442b4ab78a72150c095801b1cbe0e342a284fb1d9e03e4708469b804a39622d3c5e301a5089e34d859d09fa03741148201156e177460785a70232089a55bc0dd01a71d6c3ac80d28d370374116875b0eb2310c3048ab68b3b13f406e8229045a1d6c3ac85e71572167434d8ab718851a6e10080dd045a08a427e85e71572167434d875b0eb204643dc8ab78bba16da3dcc5bd181d1a6e36980dd045a1d6462186cb0bba3fb4622459d8da208042ce865b980e307408c85bd8c36089e4468f09044d16762ce802508ce0fdc42087ef0232128a27ec0dd045a0214100875b0a8a1d6429c8b6d0c122ae42db8b670b7217742f081c1038a2dbc5b986cf0c36221c4498dd316d211ec23383f309fa196c3818b0889fb1d5450787030c9a2b0a1a3c4fd068d141e3258f9e868f1d643ab8607068e1d3a19dc7590eae181c3a240dd810a080428380dd06762d8c2de8bf501c710cc0718bf9113a30043918c0320ea221c4468dd31e12201425d869a8e471d643ab87b881c710cc3ad85450a7e14e43918c031d0617742f08bfd18021b3c0718f6a900f221c30d4723886616fc01287590eaa17ac7f58363110e2ebc6e98309100a3cc425d872318011a6e01280ab175e0104184814d02562f0c026817b00e6044c5be45bd810a0cec5b180dd04022fdc24dc11908722ae4300869b17fd0cee100808501ba17b424d8507100e221441c88bd16ba2adc443889d16e616f419d8b6b15f610d45b44afb96e60c7c57f8b750dd22dac6e9875b0eb214e43aa854315f62ae42db8b6709be177425e8b6f1f3e2d4c32583f295f70c7c57f8b75071a0e1c30082a116e22bec145841d15d92bfe3ac875723410cee06e80850936141c10085ed100e221441c88bd16ba) (ReplayFast.packedGroup 6 0x2b7c30086de806f000401b85a680d7013c08c820b166d00de01b806b0c8e000455c860b0d9a106400085e301d202142a285390a8638542d18a97090223e451d82690b2900de000843f0c8e000455c80851ec603a42a285391c2a12040648adf0c021b7c08c86d11285000607180d30b7200dc56f8001015603a40d88c1d004a119c1fb81190da2392a0d8c037000202ac07481cd0d36211c3e982250361073605580370d9a2b7c00080e9044a196c05580010232089401b86cd01c6034c2dc8085089a0a146e880e917c60ce461285eb1d2a215c12e81ce81c700dc56f8001015603a40e686cd0b76038c5fa8a49009e2e6c43384911841038e055803701d2000456f81cd0d9a1a6c6e98887200208940718618839b30745fd80250b8a119c08c859f07ed00de56f8001015603a40e68c1f188600942df803717fa08b610985ed02321b4c3f64037839a1d643ad822d189a18042db85e1189e000460f802515be310c05580e9010a11340538285006e2e8c08c86d3009601cc3e68f09102e223416b907507b6001c5f087b8845b073456f8c43000202ac042838d070e1a34363822d17fa113401b86df054a046407a8912845b073460f8adf188616fc00080e9201507360e68adf000202ac11680e9010a1d647ef85dd14d6187467180d30c020c242348b8717162df42df900a861317740698adf000203a460e86c317ea013c43241cd845a02141c68387039a307c36185dd0d1a034c01b82a117ea0a2c53841cd86122b7c000822d01d21d6401281cd18861774535861d19c622a406985e70c022fec622828b03310736000802500d62b7c055830908a608b407485bf1cee211c6e987d3110e00dc0e68a6b0e3e1afc52541cd8b7e00dc07481cd149e2ff20e6c037000203a406985e1189e41d4003834703990c2611680e9010a2a4401bcadf000208b43ac82250416310c5fd8a6b0c3a1824671400195be02ac11680850612141c0008b6f16ce3f7c2ee8a6b0e3e2d6c06986bf0bd21c245b1400180ba0004361871f006e2e240428e22806f000436180370e3e30e43ac875b189a18042db85e1189e12f42d285bf015608b423488b31ba6221c36980e90c2617b43258bfc8e3f02ac11680850eb61d647ef85dd14d6034c2db86bf0bce18045c58bff0e13083446746c38eb61d6460f8c210bba1b0630085b6800302ac11680e9010a1b1c0008c1f1fbe177430e8b8101a609745fa820d022e0a2c74a40018bd202ac36380e9010a16fc01b8613110e374c45986c1104a000443f8ee90e111b0604285450a7e14e42a18984800303a42f480ab0d8e16fc30988871ba622cc02e80851e6200043fe8fdf0bba034c8108b7c8b4b021429c854323363ba426f403780ba00dc04287d48a0f0c24055822d010a1d6c1c68759070e310c60e8fdf0bba2e1c06985b708d22fec3008c4505420a2c4d9430981d202141848507006e01742d28c1d010e047c5d081211cca2e1a2d2c05d006e02142d28c210faa02ac07486c117ea1b342dd8a4916291b063ac875b0c0216dc2f08c1b184602ac36685bb00ba03a4042844d1ba2029c142831f173604443608be317be2f1c61285eb0dd213bc77846c181561b340748085180e088c74a82651c462e022d2c037010a16742d280d30bc2017407480850d8231640538ba71cca388c5c646c18b4a034c2f085430a72137c05584670d9a191c11686c30dbe1b0461d46c380ba03a404285450a7e14e42a180a70c9612f45cf8e651c464152325c085089a1ab45a145a58156119c3668647045a03a4042875b0eb214e42a185a50c0216dc2f0864b18021b0c5fc84df097a2d12361cc0100ba14e42a184471faa2ebc2738b288c9708342f684670d9a16ec5488617088e221c44288891ba620e43f7849114aa26b42518111174d16965ff86df041a2a7a2cec05d0fa9141e18480ab045a03a40428b6d16e22d9c36684670a0e38c444487ef0b3a2d8c484849116b916760538b5d0222128a283cb6d0bda17ac5b18b7500d22f7c47c8aa0861302ac2ce8b6708ce2db42f485bb0d861a34323822d01d202141c683870eaa0e2c2a185a1112e1b7c5798b5b153e2d2c3dd82a1007a23e40318be317be212c44e813716ea2dcc18485070e062c1a2cec0ab0d861a34323822d01d2021401b805d0c9616ec36f871f08ce225c59584470f763d2c2ce8b850bc216945c647bb953e1a341c68387054a1134579828d155d1c7e2dd805d0d861a341c683870e3e3d2c1528b9b089a29245fa471f8c8e0e341c0827f170211ac1328ad08b4b16944d6459d806e02140e8825d0b7602ac074871f170211ac79591930b391c7e01b808503a209742f485bb015603a4233859d1126221c718464b81561b0c3238c1d08ce3074346822d01d214e42a186df1656111c61b864b0bc2311c26f86c1897a2d0a325c0e9045a2cac3468085070e034c8448bfb1b860a2c57945a59ba6221c79541cf8612073a2d0c285051611345b1459f9d2e24c20ccc20b0226013c0cc42119e62371c73741cd8b3e2f3a055c0e9010a1d6c1c685450eb214fc1c385390eaa1d5c1168c1915be30ac2d080ab185a17743408ce301a63a0c2f3860117ee0a846198c2f041a0a2c7008a7914de221420e883914e61cb40ef40ab8b42097460c8adf185616fc07480850eb6151429f85390c8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c56e43278016024a087c00b021e024c631410f982e200c005800107020e2c26b831516060c941938c0517ae17f40fd400b83ae2ddc0058c4b021e034c0008bf1182e008c10d831f06c231842ef8c2700df10cc500400b821e034c304806f182e00045f881d716ee086c01183870716174c2ea8c61184e002c3ff8e131ed6310439881fb0699043e1c3838b06960f941a4406f870e0e2c037806900ce0d22037c06900de2bfc631406f982e00045f881d716ee086c0118c0500923a9c4058f0900de018c5d5810f1869075e02e8c1703ae0fd4401873500022fc410a83810716135c18a880904662a0a404c759070e1d5c1c5834b069217e459044d780021d641c087550716135a401c00117e21d643aa82ed05f2487c630473587ea075c0008bf1182e08541c087590eaa0e2c39a84d78ba6135c90f47358126318c60b800107020e2c18a8a83046630141928b0287eb075c7948c6300022fc460b8215070e0e2c1fa8c05047e0d2c27e43f583ae312c6318c17070e0e2c30481fb17ae0d341938185186a1b4c7578b1883af31040eb8c0514020fd42f98c170a8621f429f850901a600045f8821507020e2c11985d315ce28944a68a8287eb075c60280d30e6a08cc2e88ef707ea18d239aca01188217ce62581df886a30d20ebc1df070e0e2c0eb834915fe2f5c0eb8c4100022fc460b82150a7e150c631850909de21ec11f887283bf075c0008bf1182e08541c3838b03be202440183e518c60d2c2f98325116e1d6c3ac887b0bf613ac39a86e918c2174c2db41df80022fc410a83e518c617cc0ef8f5118ba12445d54a7f8b561d1253cc38707161c9c1a58e7c94e708040008bf1042e080c5bb82d71809099e6138c5700022fc41c68545070214e45c882810906099c7594a71830e1384271803f0bbe11cc2084a6b875a159c26784710a09298e1c4837f0625295610c82611ffd293e34385db08f9292e3aa87570f45223e05b90ba817f02fc44749ef8b664974282484d909a27ba521c5dd1fd928ee0098eec88d311a451d8cbd08ce32ea51dc46b08da3582234cd6f198611a46b349ad86aa48a24c2c4f3051a1da24a7c21716e124c61e8877088a30f14228491386ce38da459c56d195922be1e08a4291570f2c91a48a9878e370a452c0c504f1227689b8851044a348243fc56d0b3d1e263c9878888a30d9c228487587d2091a434c0f5054521960008be517ba12f45f6486184c6315a3e1c7c30ec1215e000826300091f8e1c687e290a3085c1018219190d20960a6818689af135c189460d873a1832402c3bd0e651ff62df802f043238923f8cdbf1bf91fb60648dec8fc7000413d47d987861da22cac4bd0b291f36000838d070209ea384c3a90e1116263f884970b111a6e1ea869a8f7739741ef47b980da44323a6c6731ab50fb61b383ec8e3f0f841c74709818a36f2363c3ab0cea1d32361c0c71f451a6e35582a48cb719d483b464b8f3a20aa30ec565018e061a30cc0c51b71184e1d681868c1b0d9c78a4317873a0c5a2e5d04710e90c5e16f8367062d169e1e087688b4b0edc77e45a190de36942a8459f893216322cac4bf19d5146e2ac85790f22166a283c3c71d11130645287e301c1129e131901a89370f448e743ed873a466206bc3bf01ad0d962f5842f0b7e399a198c3311d8d0d1e31d863f05490c262d585b10d09077e192828b03bd0c062e5802f10a20c0216bc05b1fa90786025810f087201ca0e7c5c10c2d071e1cd86530a9e1d82056c261004e11ac3db87d9015904262348ff881d31b7c13e8acc81c7172c1308fcf1d31021631d92430d0100de01783f880433dbc000c0850002178c7bb8ab905da00840718c09006e12ec304875b0a8a14fc29c8bf71d0a3a0c5b4885f186500de010803715be30aa01bc02100022ae401b8601185d00de01b80211852038c604808500023ddc17680e90d1a088c457888b1c52380c1b2851b07b6161c81b40e3806e0084614808500023ddc55c85e31ec614e42a1830b04d230c42718bb51eaa130456f8c2b0c023cdc5a68aa50d920834617860317ed00de01080e3006e30c2071caab000100de01b8001010a3ddc1c0838b0df6078418b4037836230d4010c0210002110c0e340218002073c2d380010bc6034c0e782250936000455c86d3010a3ddc0e785e301a6089408c853f0a721d6c2a28e8301c60c2c01b85e701d2013c01080731e12223408441cf810a000401b8f6304ba2ae42f180e916de3f7c56f80d30c022d6c5b68b630da62dc408b820d0b423a52071c0011572178c042875b0a8a14fc1c385390716038c5b28adf01a63a0c3008b6d16c60d2c06fcb75064a037a071c0011572182400085a7023200dc042860b11f2073c7ef860b00022ae42f180e90eb6151429f85391d06180436980e3160222ba0e7c08500023d8c12e8ab9181e2ff430083ed009e3f6462641b18b32129a010c60b0002178c0748085004206c47ef8007177221a41348c0e836300042f180e9010a007c55a826901c500de0008ab90bc60214323803715be06c45b686cd16da0e341c380d30c022d8c36f8b710542083430641b1810a00047b18647071a0e040d8827e839b2e5c5c9832b175106c604280011ec6110c71e80c91c2902ae24c8b48806f191c055803681c72e1c5be8b8f191e2dfa055c0011572) (ReplayFast.packedGroup 6 0xbc2e682190856038c00388bb110e374c7078037037612ec176868a800f17ac2f680070cbe2ff2071cc4300021d6c3ac85e5189e038c087c5e70b6d038e0008be90b9a1d5445d8887014701d459e406b801600043ad838d0a8a1d641c0853900d617f411883510cbe16dc31a862f1e06175436c827b08f6043c05190cb063e099c18e8327189a2fa46278007179e17bc0d88c3909de038a193c001064e00142338b2c864f098c52f8ac9042e119c2368b691e0a2e0a18ec00117ba307c180c263159d099e03085390a8a11ec000830117ba307c131826700022f7460c85450a7e2d9c10b81191a46242a180c5390a8a11ec3ac875b0b6e16e432f8301185a30c461986e9185e000400286390bde21e444887f7108a129c5c182171e0a2da2180c42d0852018413381b116d5099e1c085391faa3c140c3421184ca2dea087c00b00d608c431a86d906ed038e0178f1880d7002c3ad838d070e1d5c03585fb09221b6414f86bc80d717ec0d8806b0c5e3c0c1c68387054217ec31985b900020e0413d86350d7e14e42a28fab08f601dc02e835f01aa3c140718211000a2bd40878bf6842300041088beb17fe31340eb8c210406119c53042118a8614e426f800104220a2c087886517d22f742338af084232ff45fa8b7d0852225a087c203051629da071c001187630a45f28bf9187a2e14101828b022e038a03bc38d070e0a84000838104f6084403b810f04ce30a42168b6a84cf10c42148b68821f043c133826303be183c5fe42678a8614e426f800117b221941458ae8821f150c29c84df14be2b2c0ef886480ef00041c6838104f62fac4a78b71187630bc0eb843714bd01ae0d88001071a0e041c387550eae08ec08782a104f601ac5b88c3b185e31340eb84370da2090c566406b8002099c03b8be517f22dac0358c3884cf00040028bf7185a098c14586c504cd01de00086cb00ee2d8c5b08b6f0516098c133c243157901de1008001086e04641338bfd17d20a2c2f8804f00ee24d2133c6cb0a8a14e456e85d50c4e11ec93582108487189c56e4211800230645fa8c1f16ce2f74610806b84c601aa0efc203042e2d8a0ebc00117d6098c626410f8db60fa43d14075805e374c70780370e0606ea01dc28b1579002e0008bf1001600ec10c8c4a8077002c5398bbf040200045f883810a720e2c2a185fb1e06318418d82fd03ae309c27384c31615002e3ad8759001600ec62585fb021d00ee005807518c600045f885c10bd600ec5df82111c1e221c61a86d30c2900ee005803b1882151429c8d1909aa176c72b848103be30d421c8b77043f017458641df80022fc42e0800b0076310403a8c630a8a14e40ef8bd7043e08445df8d1909aa176c72b817b0901087e3fb8e0f1072221c7899075180a318410dc5df01a508460008bf100561d643aa81bb11fa0bb476d8c6083bf00ec620800b00ea318c0008bf103f613ec2d58fd31a3231845df90751c2e23f2005c21116ee077c0008bf1184e1734017803b188230d408c821b18961b9c5eb804d00e61fe43e582631ba6315c1fb84650076310400585fb0eb61d542e8862d20222be434486bf180a317412e8fd8843708445bb8c350232077c0008bf1184e1734017803b188201d463185eb045a1b4c45d8c05111a21f478484fb00e601345eb421183be309c02e8c3500022fc40848b0d1721077e61381df189610ac61a41df984e077c5bb842d1869077e2fd8c27001600045f883810a720e2c2a1805d04763f547818bbf063631842739024807701d4631853f070e0e2c2a1850b03be309c01d8bd70a1213bc43e8c0506a60cac587842f0862312c1ee8b768077077c613803b085230d201dc07518c6077c01d8c4b0bf61d6c3ac85b7184e142c29c85430ba63184103c4df03c712f4599403b80022fc461385cd005e002c3ac87550bd610bc10883631cde31845df8887061a04ac6e98f0f006e00ec25d831d04cd077e10385fb1896077c03a82070c1217ec10f806700022fc462585c1180a318c7f581e3110e22145bb8e0f1072086a10fcc63180a142c29f83870716150c5eb850906a613bc1958b16840f142c03a8c6300022fc429f854303ae312c2e082071fd6221441c821f17ae1424789887d1809087e03a8c6303ae312c0008bf10b82081c7f588851072221c707806704362ddc0118e4703c6301406985db10c1078e0008bf118c6312c2e08feb110e383c01181bb05da22347848885107217ac005804f090a078c5df831f1be6067c1b7421b80ce002c0008bf1007204ec6028089117a3d7c5d5811b1721081e2f981d78eb61d64087c5d50b6d01d6500800b00ea312c32f8c050e463104302800117e2075c101810e83af1d6c3ac805d0b6e2ddc2ea8431184d043e3918c41021e2ddc21b8c34821f002c03a8c4b0e463104302800117e20e0429c838b0a8608ec7d58f031faa309c26f8c61177e0c6c2ca902280eb1c8c62081df07ca2f5c005807516ee3c2c602805500022fc410385c10ab60c7c57f407587ca2f5c0058723188200045f88023043e013421d80750f9220e432f8aff180a0c7c920400b80162bfc631810f0016075c000821b048e374210dcc1700022fc45bb821b180a090c27e410f982e00045f881d716ee086c0878c41064e318c1b08c6105f21ba442f8301180a309c2ea80d286c3)) (q (ReplayFast.packedGroup 6 0x146168b691706171c10c86cf1ebe00de3fb8e0f1072221c01b82670bd6185201bc04f1681007e01680010eb61d643aa85db1d961a0c34486bf0dae24441208037003e00145b48b83185e2fdc089828b14a9007e1c6838705420124106801e809300045b18bd917fe3cd45be401f800217b4024804d16c22fac5bd84390516007c0cc404d8b8209841938b5a8093297c52c843905162dc201bc00117ce30ac5b68b87188a2fec428811904c22d62016c001071a0e0413c8ecb0fc5001e03580010eb2001c0168be71856307401b825d00ea2db42168119042e1fe4024804b009a013c5d08bcd17f6124419b860903fe311467180f50d96250a03ac38d0702000410f8278806f01ac0168c1d1856002c01b807481170e341c38491054208bc7de407580d600b4003800b011606c40008be7042e2db4100820317f60b5c5db805b183a0e341c385390a8630dc27084bf15960b0c13082ab00ea2e1c57486d701c60a92045c06b005a30740008be70b9a00bc003800b0eb61d6429c87550a8606c461b808b0d12119478e88470f7e06ec176871d040e311a045c06b186e14e42a185d91f7e078c6234075986e1d6c29c87550a861a0c8f38fbf188e12f4598402d800e002c000875b0eaa00b40028c190b9a086403a8c2f0bd21b24045810f1c021ff444384650d1217640518c30821f0004002821900ea30bc36485e9183210cc5b4805d021e3d7c5c180330112046c1bb410f800200142e6831c81171b24000800504323064017838d0702097413c8e470ff6383c40b88871c0210cc5b4803300ba09940448bf7020e0a2c16a407598320004002875b0eaa1d5c36b807516d210cc087825d0d0e0cb48f38465050a30c478e883d1ba620e44438f390115043e21986d700020014017875b0eaa1d5c6e68e4708ca1fdc70780850d0220e444382850bb23ce4618808ba0ea099a03ac10f00020e342a283810a721d5409d402d800e002c000838d0a8a0e0429c8755005a01d404586d7021e04ee23e892a821f01741c6853f070e150c019810f01c60a7c43e822f1e1604ec2ce850881c700cc377408b885600040718beb0432089c0198121011602245ff805712122e92071c6d30002038c0e78201041a2f6416b8f0b175a2fbc1b281b117c9073e2f4842b0b7e1b4c00085390a86073c0d8886509be2a4c704822f10ce2f620e7c0010eb21d542ec871b0e3a12ec18688c51759038e2f4842b0da61d6c3aa821902121ff40e78465110e383c80d825d0d1217640718f4f06ed038e2df835080eb002c003802d085616fc36980010eb60e342a283810a721d5403a847d04f21a2434385d90dae038c11282270bd23804467888716f60d461a88b8c844f00045f581091715038e1b08b7080eb002c0358007005a10ac2df86d300021d643aa80e3044e2d8410c836116e21b5c8178b3b16e601d4403436180022d8410c85bf0eb61d542f48e010ffa221c2328e0f2036097434485d901462dca113c00b00d6001c01680e3085616fc3698001004a0464112822706c21b5c5f58e01110e22346e98f090c12034c7c980730bb2219402681fb17810d8621589430eaa002c3ab8360844f0464005806b01c610ac36987550eae089c4a1836187d206a43d342278232089421586d709b2089a1a8c7550145089e06985d918b240740bd8bba81c710ac36980010a8a14fc12080e317b22d8c10c8119152e243c36b901281c710ac2df86d300020e341c3820d152e1b5c1508a6f05162fac5b8802f045900b6369800117ba170401682611702038c5fa822716ce0c9e21c80230459089e0198bf500ba0224083811b17363d341ed8a4b0dae0dda071c00117ba00b41308b8101c62d9c01981210115038e0008bdd04321b4c06985d9184600045ee84390c36221c70788fd02f62eca016c00117ba0864369802d16ce10e40118ddb1c8d00b61c68381000200b413c803301c630841328bf500ba0224083811b044e2e6a132c0330716150c11782d700b6022c78381370181038e1c68381000209e401985430dae043c0718603045e3dec16b805b011602d4682410f8eb61d5c30086bc81c70e341c39016805b00045ee82190da6038c5b3802d071a0e1c5668a5f0dae08bc6108bf505420a2c55d40e380022f7421c8023159a391c36b8e0f1842221c2f481ce800f01ac0058001071a0e0413d800717ba307c1318acf183a00b60d881dc800f14e42a2847b00d6000400385c5005a1794071810f0d9e09940028857005e0864723831d9c1e46c2132c10f08ce10ac596410f80020e341c0827b0eb61d645f38c2b04c6119c3688ad10d821b7a071c75b0eb2043a016c06b000e14e42a2847b00020e341c0827b01c600b42f585ed04ca099c2338ac904c62fbc32f8bd884cf30cc32f8bf684cb10ac0ee87231865038e0058001071a0e0413d806b17ce30ac1318467159200de21481b1186d00b62e285390a8a11ec000838d070209ec367802d085610cc002885716d200bc10c8e4700ba1fdc3fd8839112a00dc2368b831e0a00cc5ce808d1ea208bc5fb403790ae2984451822f15ea3d445fb402d8d9e17140008037000a119c564826516f600b411282c116c2048449f402d80021d5430b8e25110e00b46e98bad07e60c3425d868a806f1b3c2e2802f04c63cfa003c0010eaa30b45f48c430da6) (q (ReplayFast.packedGroup 6 0xbe461e4027804e001c00580010eb60e342a28759070214e43aa804900d6487c03a83230db609ec8b1808b009a024c02d8f5708f6028c00280ad98120be461840a381462a642168c0705f2308a051c00117ba2fa421684671521024e000838d070209ec53e8a5b009610b404982631f562f72049cfab183d0136045800116ca2d840268ff516e5022e000808b16ca08545b0408b8002085c1108bda80eb1d5400580070eae2b7403a862700ef1e8c0d587a080eb1d543ac806b243e2b742ea85d10b5618d436c85450d7e01dc226806906be03d403a85390a8a11ec0008bdb16c22f940028bdd17d2088408c8437117e0094254407580ea024c0458b73184610b461840939816301c2188b648117085417c898280eb00041c6838104f60c043e78c39181e307c1778c4e80d70e041c58ae715b9016e000805b17b62fb417d8bac80b72ef417c82fd17610126013800b071a0e1c024805b0bfa08cc87f808f023e0a9436c863480b7002c0038049070e0e2c695838d0a8a14fc1c387550eae016c3d086d905422bbc249405b8eb61d643aa875700b63bbc0d181a5011e090c3d1405b80b2023404481ad22c61e8a024c00b000e087c2a285390a8601242cc832309ae14ac36c86db0902113c27385fb00ba3e1c08f835e8093001c2a2853f070e0e2c0248093069208cc226808f1a4618d2024c5430a7e14241ee4027800e00041c0838b00ea012411f805b00d6009c1898b0d00022f9c1c68381170e09e41308996804f01ac03a8001009208fc02d8be7181a085401a800117ce0e342a28089023e04845d080a5170e025400d802704c2049409581b7179a1fdc02887ac80d701d40008049047e016c5f38c0d042a0be417b8c47176e00d4044811f02422e845c38c2b015a034c2ec8c42809301d40008be7181a0854024806b14fa0bdc0458bb680d701ac03a408b806a3be2024c07500022f9c606805d00d6012417b8fd5176d01ae02e800107020e2c7ea8312809300045f38c0d042a1d641c387570716012460e808b00d62fec6068387071631241a58a7a81170e1c1c5887d185610a461b84fb01b901d60008be7181a08541c0838b16da091c03a8315188e0be453e8b27009300045f3802d14b6098c130804880eb00041238b6d17ce303410a8c2b0232022c48780a317f601d453c8c488147151429f80d3089a17646918c430da22a5a045c437085a30dc01b8c1c80eb1d641c38757071601ae1f2860506921d1a029c4cf0bbe0c4c38e4049970e3b2c621403b800208641128b60806f1d643aa85df10a5007e49b8439087630a2003c01f00ba001c01b8ecb003e00e41c689330a8a14fc29c85430112047c052801b028237fa01bc007003e00dc01d8039005a0224090804f133900ee02e801e806f007c02e800b00d6001c00f8039011a00dc016838d070e080411780491856310c5fd82630da2014c24886df188a0a8401d40539856310c36885c704c62fec5d0828900a6044416a88151026383c7ed8f9d03710126117804917ee10d40d88bf8809300dc1178039005a0e341c3838b00920a7c1bb88b900ea2afc1448b9d086a2e7c39184fb06a6073456340758096098c21a81b1187101ce2a2853f0a72150c1448e1880930e341c384910dbe0a8437780490da616f2024c5450a7212040278ad1157a0a2c6268c2f08d62e2a01bc039005a000400288a117ce2fa42dd805d006e10d45f28723011a2fbc100822f0bd62f6430a888510723d447898b95178212440458adb0dbe0dac0ed403780022f9c02e8be90b760014450838d070e02341178bd914922e5424880370dbe075c150828b15d500de02b800117d200142a2853901c612045bd846b1591007e003806b0016000400f8037009a01245f38263188501360008b6104c62dba024c00b00d6001c00f803700961b4c0248001044a10e408c807317d21704011825f045a2ff40268943023a10e454b8bfd00022fa401185c106aa002c3ad838d0eae0ddc5d1918103c20fa426d87cb1e122c6c5888e0f111a3fac16d81ba809b182443e80690a7e150c02686de80e7012c08c8439044a1b4c02587550c3622243f784a30cb22cf2025c857185900de00f8001009601cc0028c2d16d208642e080230d9e00dc72340738096007c01686d300e601d40888b5d0362124479d8b6a80eb012c000802d003e01cc5b082190da601d403184910dbe299449082410c12292c07a836b03fd01d60258001005a007c0398b610432028c43e860900d201d2051cb5d00020e341c38241053e3ff45b14075814607fc03a844c81471b4c4318ad680eb14fc2a18339066e0dac75a85990a1101ce36980010a7e150c21c822514be2b3412086df00d221f4304804d8d5a07fc0d88339066e1422025c049003e00045f38c2b18862db436885c70232085c01181b90ff61ffc40b87ef1e120b6416a83db0096119425285871d69012e01f802d081e012c5d0811d1d75012e0008be70046085c08c804b051201cc5fd843710fa30dc28e8eb48093007c01685450a72120402780491856310c5b68b870da211ac08c8ad1123a3f7436f4049803e013c01680010092013403a8b5a809b1b4c21c8119009901d6369804f0a7215142408001022e013421c8b6f08d62b4a027c001009e08445f4404f84c609845c4404d81d23f7448d40498002) (ReplayFast.packedGroup 6 0x22a209dc24f009e0e741e3817b21da0e3a095c06300d20a7a094c1290256088c1108c78825704a4683822518e504a610a870a809f0e741c5800106260e348b8839d07160004189817b073a0e2c0008313028a0e741c58001062604fc1ce838b00020c543ac8755009e3e8c38d411b81ee0a92027c3c7073a0e2c0008315071a151457385d9009e046c8c8801b01f6029208dc00111f2091c533410f9b460632084c67f2135030e12b80c281e7143c24f852c81d31aec758404b80961dca071c56b0059037e25a81610a11037639e87370b6d02b62b785688147159c33f909c8117093c0454093849e379c045c29f1b7a290c13c4075849e02e407d8dae80e7460c7e1406b89821a5a02dc57d0eed014e35a86af0b6d01361368273071d012e2ff8e5b1ba9012631d86c0806f04a419082dd0fd6056a016c54b0b15009e20080cd08f900962c084610d5e124a00fc74b1a361d1200ac03f0b6610542ef8504801700e402e8443084a3a148158410800f0e2c3ab8387000e005400f800b07ca0d24814400b801600940038027003e182c000823f005a2b842f687050002124401b8439181200146178c330b821b2442440378002182c11f838b070e0d2c06f8b64805b2fdc21c8ae116c5002e012801f002a009c3058007001600041c68759070e08fc14f802d006e012c5cb828d00922ffa025c75900e6012627c8596806f001c013801f0e0a29da016c38d070e0a7c000860b047e1c140168037009229dc1448b9b08562e72024c38d070e0a7c000860b047e1c1428587550eae2e5c2cc8a7715622acc55683c1009100b61c5838706960e3414f80010c1608fc3828381062a29dc5418a8b005a2fcc5ec82f9180100b6000838b07020c54144802d17310126146854f0ed100b6000832517de317c5d482f9051229a2012c01f004e182c0038001047e001c013801f0115008e2a7856d0f85007e0058007004e005400f860910fa01a41c5838703f6037427c834d030a182c01180d3004a176c000838d0a72150c12382a501ea3e1c27385991e410096000838d070e179412382a5007203d4044402381a6176400f86df0645007e1c5887d09f20e1c30481fb069a06143568322802b009400380010eb20e043aa838b00a60094003802d00020e2c1c08315160a016c021801f002a008c0328da6804700b4000838b0702001c18a8b050eae2cfc011853f070e150c0248509069a2cd4589872d06b23052024c02d0a7e0054012800700020e2c1c08315160a016c0218755167a1d5c59f80230402007c2a1833b00d2113400d903514a641c4460855102822cca00ac007005a00041c58381062a2c1402d80230402007c0138387002a0124025817b11f5012e77b834d03ed0126100860b144a23e2011c025000e007c06985df005a00041c58381062a008c582805b008601a42a1887d0a7e1424095801b0bb605ec000838d07020a0447d8d1f159e2bb415789448047009c0038025003e034c2ef800107160e0418a8049005a2c141f2887d09d6034c2ef85db00d2016c021804d00d6221c445888d1c1e380c784802317a60be45e240238a2e008c02582f9189e2dcc3db808902422e32025c7550096304a011c0231f6101ae30d8a5705f21b3c607404d800213ac3aa8be917da012c28b881d111a1b3c30d404b8e06280a024c00117ca001c012802d003e0e041c580d30bbe0c540248b04804b00b400f8027000e00040128be51816306c10e80d30096221c7298c28809700045f2802f181608742e08e0f203606ec02485d904c630e2012c02d003e009c003800100963fbc0008bdb04462f7403480d30c36221c6e9804d003a00940148b6115b22dea026c00117ba16e41fc88650bb22fa472c80048097007c0168027000e002c3ad87570096301c10c804d00ea01ac35f86c923023042035cc070126028c608806b18a22dfa051cc0700020e342a283810a721b5c6048c0f04f611ec1318467159101ae10c806a812708643ad875723022bac608828d0bd231445cc8f4f16fd01d610c8c090da604245bf806b09221ab45cc81110242250a035cc1106ee17a47a7404d8c1600042a2853f16ca091c2268c090da6046454b8d23121d012e01680270c16001c000821d0096091c54c404b804e087400f80d30b7200b4003800b0eaa1d5c025804d005e01ac0dd8e0f110e186c35f807680d7009c10e802d000e007c069860b0096013443e800b00020bb403585e514ae186c59c88870dae383c62c8377099a17a47a78b8c80d700bc10e84eb0b721d543ab868b09760fe44218dd31c06221c289861b0b0e1afc3d0404d80020e341c08c230bb201d4131827b1339012e000838107161bec17c8315138900b601381dd000e009c00f806b0df600041c58381062a012c5f2804901a6176c61c802d04c62b12025c43500d61bec000838b07020c5406985db00960014026802d158901d62ef85d9183d01ae035843501a630c42ef81dc80d730f410d81dc803f009c035801f00e9022e382898880eb001c01387050c1600047a2806b800e0004013860b047e1c140358059011a00e40ee898880d7001c013838707160d24000860b047e1c1429f87570a862bfc284806b15662a2c554872d187e10d4619406b8eae2a6c1c3838b06922a1c29f85430a1203cc54a404d809210d405640499816)))) (q (q (ReplayFast.packedGroup 6 0x137c3af461787360f0c2a7858d0e6621b443788cd1b4a419c0a587610dd217bc2e1864d1f4118560f3849b01aa1dfa309c6ad11510df6671837c8c1f17e43714173802612e2098c13100ca05ca305c6c5080d0ca61e1875302f23684466832910510ec616f8369076117ce3e681f319c5042612781088bd71fcc468906724121c9c0a784508bd312c48d945e78a1615ca2f2c3a12501174e31286e48b9b1e3c93a910c8b8f0f4439c878c83471a7c0d145c58e82056a2acc5810ab115c62b888d68b7b158422d8de507fa12c423e841b019916ee1d480c5030d16ce2bf8fb70335087610e8cb48ae73e3c83d4043875a010c7cb857303ad033605d80cd003516b62e985d106d516760e181ae8b2f031c91c40438086133c499836a8b2b398c21084631bd5138e256856109c61c5c90381491f463b2c273441da056116c3ac8007216610747e045738b660daa2adc1d70ace47041b544e38ace12b438b81490a3e138a289c5670a2515663b9878d0d521eaa2aac15b0f5514fe25a8161027e344229cc61d035d0b662af82d88a2f160402545138b020b62245c48b1f721ec200ac3ad0ace00540eb80431d1610542ed836a807300e449944f98842022222ec45d0b6d13de0038070881f13bc833440d881e10340078cfc89bf1bec3b0864721b1136e1ca8fc489b30e7475044d782f649bc0a6430b8b0244b2123c1c10c4e091a04ec3cf1f46067c0ce84d70a7e06840cf84d7074a0b7c0a48fa3098615841e78f7309b2145c84c8db7013a13f438c8711061616dc0f984db0066137c1a984f903221e9415185f71139137e39f85f90f4a227226dc3a50ac205247d184d705be06840cf83cf1ee6136428b9099013a1c4438c85b703e6144c726835301ee485226cc4d7033e261c26b8fa3029215841e783a50a720b4416582c509be13dc0c884d909b60cdc0af829f0546032c04e8a650e321c4435144f7a06a137e29c84d71f460f3c94884df09ed14e60cf819d09ae3e8c1e785390a7f137c27b85488a73135c0ce88db074a0f3c16f8f730342067c0ce8149057e145c6db88dc8a2f1d640008eb5062a0c6c10182190e32301462585fd0b6d145607b819a8a27136c0af44fd9f4605241d291db04d60c4a04ec09d079e0b7c18d803d04d63d8c0af84bf09ce39342d6853b0036096c07e819a89f342ac8538e6c89ef032c26644df9f46136c0af80cb09ae06740cf854889b7136419b819109ae3e8c0ce819f079e02e404e829f0a91136626b8fa305be0e948ed87070172057a26bcfa302920b7c1d2836922460c4c0009099013a13040af8e4c899b39348b344c3a40e1c5c86a44c185be0da489188c7003512fe16f893906360da427b437d849e0df4172827b201e36f225ec725131d090e6d088cd04850d86815845b0b06040c81a854723fa12c41b091b2895319d43c78d5a894f273c1ab89f2894b018c43d446b8ab21412017c02f08d5128e2a6887e80970f2c1d085630095121610582171a010cae69c832b19e9120e1ad89e688f70f546e1446d8e5a1692235d02d0b9a39ea233cf710edd113e10b8c888887082c63f406d80da4122201c0c721d10fe62b783e687ef1554291859a87eb1aa488f43e78942291a1f2c1e902020a8a1eec5630a090cf61a1833d071d0036028809500190f061728f24867301a419c438da05621f21bbc4af147d0dae1d6886a86cb174c2e8851486c7004c007817286c3057c81a4093879a093c14f81f10eaa0eac049922d0181024e1d58755079a093c71d809286bf19cc4a4435987a243d21a8c3cd23910136000804c804f1594013434b8002381219cc0010fc1068e3c781a281bf15fc06f432d873e48720adc3d502b50c9e1e289128167158c05943258cd6428a191c00117b10c860008b60863b00045f3431580022fc2186c3a924e50c1e1d2920e860342e48a442ff87aa45ca17ecec315ed0bee83f8a5c85f3174491142f780020c1a177c3d122fd0b762be80dd0ee50b6e2be82d987420f2c02542d785ce1be216ac49f09422a5a025c79300961e22155c57b24050a2e3c7877484e7153c4c841db882e076a136c24f24c1099e3dd858a84cb1d5492f426385160a34665426187aa0e3a12fc3a91149081e1038fc4848741a480142338756196a116c0a1144d089e186836e843b1244855413b86d204ea10dc097042b105c00341f78af207da108c5791e79081e4188da1119a078a0fdc3951b621d7a0fbc79520a5078e80191f31bf907862a7858a83bb105c25c41db800e40aa0ebc5670c25073e2b7839b0b910736146828b199d06ee1f3838e836f1dac24141b18e82132a0d1c66103461dc4299853d1baa0dfc32241a386f60e146ea85370c89016e39e805a81170f3412782a507520e3c17282e70116066605c80cb0035056e355878c8277079c71b412b8ae6100c63681131961013e0ad813b078e0e741f5812b009e09d4890404f878e0e74095804f1b6a425c435412b82b60f1c0278db5049e04ac6ce81cb007a0bfa095c15b078e093c1ce804f033202f4067812b1bed066609d815b04ea0c642ec81a3078e013c12791090d0218ec0cc41a382b60f1c127839d2186013c88490790d460666065884a82b7013c6db83c71b6a093c1ce8db904f207240ad90db01f607f20adc39d049e09e41e38f810bba430c8e68eb100c2) (ReplayFast.packedGroup 6 0x37a423084630ab216cc3a080dd0cbe122c1b7851f0506470c3d582471ec227ca0fcc047028e161c7d181af03f20f5c266406d8b0e06bc03687c7008e14dc89e866a8a6f011c3e3853707ae01b434587c90d7e1de42c3825d1bd21aa489e8559226a0dbc39b873d05f616e43e78d4f1a96353469386390be21a5444d88931f3e197437f86fd161501b63e380470b0e01b40d747c9948a1f1e2c381af13e6011c3dfcde9039902ae25080aa8cd7129c4f046658932283231bc2d113bd05b617e816c8a6f0f5c332867101ba0b7436b90aa89830edc436910f10ed011e02388f2865f14d419744818c8a16da10dc4ad0ac2086a1c2c2df06a50bf633e866b0b6d07ee0fd801a84cb153c2a5895483ff13d404b40df81a2159422d81c8808f161c0d7857f01be14fc02380d103ca3e540ff826503360e1463a82fc860b04440858cc084cb037c0238f950b0e06bc29f87b0839311f48218480808f161c0d780df0a7e011c0b0c0b901961f82023c1610f7e161c0d780df0a7e0c1431b87b101f23c840e483a9030e14d429f857f0a12105c20f8265008e023c26091770a6d18de2bf8d1703360e0c1c28daf1e4214de1d481870a6a075c28484210c6e28e40e4831a860b161c0d780df0a7e05143d88587035e15fc0b080df03360e146d782fd884243e2132c3a91f2e0bf20c9c00122a1058651989f301be161c0d7853f032207e41d48161030e14dc18281c902ce064c1328169076e460c531835506e61f1c3238835146105862c380df035e06440b0430582ce3edc75480a482c305140b0426583ae05143818ea9060a09920fcc0b903f11efe2c381af01be14fc0a387e31f451e9e2a7854d141d037e06f8a328cbf158425684170842001c73184631bd629c20b0c16702c2197a3a6c49f09322cba390c535096a20922f9c2d1145d14561e9851481bf161c0d7857f01be159406881e508b617cc25a82150a8d17ce3a682f9a05637ec00341ff82ce06447db81fb9d5231d206fc0df028e161c0d781fb02c21e9a0fdc0df028e15842568587035e15fc0fd819b07060e1c2a384630842006c6f5813683f7037c0a38561095a161c0d780f901fe1ec46f581370716025a06fcaa301bd07e60658fb6839b0ae416889b8832f093c3e44035806a075a06fc0df13e5045608a87b082ff0af45364115896a025a06fc56d0b0e06bc3df81150f4a073468b80df032e1f2a06fcd1702d2161c25a82e5026e3c8420b848902fe037c0038502839b07ec2f941978d1615b40cb81910f6207340fc8727216a235441084a30b1a128450541f98d16073406587c90f8e0e24129868103f20d4c1a6822f249107e61b782f8839b1f243e3838904a6191c33881cd0e4e42d446888d51b4a208493684a3141d07360e685b720fe188437141cd89661be208ac587035e1efc2bf87550ace1c0c0ff8721097a0dd42c3870318a63e9c0d781151a2e07e43f587a90d7a35740e682cb05a229d23f5cd171efa0ea433a87eb02ce064c1328ea90196075c020827c8fd739cc1c292188ae73c842b941158b0e06bc3d880ff0196075c27480410fd61ea465c811519291fae33a827c83ff161c38185670eaa06bc2bf81ff0e4312d42a38f210912037c68b923283ff161c0d787bf0b0e1c0c7d387211a2e0dbc3f5800f019606fc0ff921303ad1fae0a681d70fc702e43f0c42100351c8638185670eaa1ec43f087a91ab619ec39084b3012d1f8633a87c68fbb05340eb47c7819606fc13e47bf8ada161c3df87c70f9712f43e58837104216343e7c417250d1f2e1db82cb07be0e441ca8a848f8f093c3e487c707a603dc03a85b28f930ea486b47bf849e0f4c38187bf04ca3df43e3c16120691f0e1c8924e8f7f0ea412783cd05021efc3d48d151ab619ec39047bf8cea08cc1b585e10e411eee33a8dbc8dd32334833878124da136c37485c320ca1db2381cd1506d619d43d445f3857226aa0fdc84f0e0617cc50781fb13b11c0e15c89b48be721fc43782b91b4a15444de41fb86ae1c0c0fd43318be60cc23dbc94b092e25723d6c703142d1e9e3d881670cbf3edc754865e889f113c681478d837a36e413e876321c51e26852903a8eff005c007814c8eef28ac3b5c2c91349074e1e3817b0742093c027827903a6135e12784d7025a09923a6ce351bc51d1665e810b19a9187e35186e08bbf187c3714583802e1092098c131053d0286339836b0e9a0eb42b187551d1e116c2c18e431cea38fc2ef80a113dd1cd619285b68e6304cc8d9411b87aa093c13283ab0eaa460c8239109218619ec853811a8cd319ec33485b68e4b4444936433f867e1bd48f2459f815a3684436856f0a9a167a38ec5af0fb91c2e3cb8f328e0f1d5c22d84cb0b0236542a3470587aa1ee2377c54f0b1a373c69e46e78ade1f1c056423184621b8a360c6e91f410a063ac8e3a82db0ea406881e5071e05b4140469f837a36720b9c17308251a5e80389331bd908c62e8839f065a093c75888a90cca08c42fe90cb0b6e1d641984117822e32ca344c3d10f2a4432341c24f07a61d5c2c2815b0d5643ac1c78dc30dea0cfc3a543cf879e1a0c73940a19d0a0282170c24f07520f4c83c90c323061a8c152811b027e44241708543168d1a0e0af91970cbf118c8be465b81a237ea312c3fd0a5223fa00fd0c3003d186e1cc85c889bf)) (q (ReplayFast.packedGroup 6 0x328c0b4c417011d00ae023839f00120f2c1f580ab005608ec651402b808e002414883cb0d5e02ac16e81c102d200ac7978ca2805705ec100825d000a336c6998d7b19ca22f40158daa82d300244234167849e370492981eb1086206208ac1f1022a0e3a0b0c1f302c104362a688c2819f141c6cc81fa8013033c02380090b0e007420b807507d2013c1e3824f073e001c1c7810d0f421ab475888a90202045406e852b0912499208ac2e703e60df2086c007009e159c08684ad24ca118404b80751d62141c35c8e6106d6156c0e981e91bd504361cf83c7049e001c1c784d70a56075c06580dd05ca20640cc81f10a0d03763fd86f5083e1d1a067c009008e1e4c3cb83e9082e011c02781b109960e7c3ab83c7049e03a46f885430e7a1cdc0b68589009e025c0c18dcb0c8e28c44bc89cf07322902041c7550abe398a02fca33137622bc51540578ba2489a004c4170af6011c00380570f3a00242c4845b0cfe413c0be85631c86033c71f8dac8013011c004808f07d2017c4c740578106161c02b87a1014f29149434083808e002404783e9033e017c1394057808e002404787930012015c05380470f2e18d404182d507d23202041c00900ae029c02383e90106082413940a7814e3f5a041c3e901fe263c10480a71e4d015e004808f00ae011c00480830932127c06e810d0db23d64596410d87d2211206ec57b000e037c45f4083808e0fa4004808300bf11341044057801218d402383e900ae211416a4057801218d402383e900ae017c11180838012263a02fd16119a1015e64f810d19ad0026041800900ae105c89f40578106002402383e3102a064406e8115082e015c04481bf006609f4338805e822b0374041800900ae205420b8089037e00cc13e86db030a08fa06ec0830322011c2c3800900ae0f8c40a839f01ba04543e841618e860d3a08ac1bf006609e413e8389220e0d243d081ef0cf6144206ec009102a020c20b8057011200cc0c2841f10ad0026041821b0011017e208834d083e059a00ec19f008d00260418047102a161c0048a45082e017c06e87670039037600381690f921e842b1867f248a045202fc4170999002620b800701062054023839f0b0e14ac004824701ba017c0b0819f0af608b4270854109661f3c3904161837e21d427086210cbd017e02f81911cd6457419e86db0489037602380090b0e14ac003808307c620541cf885d033e091c93b822d01ba201c2a1862100c239aa06ec57b0a121084175916a8013161c0418815008e0e7c2758589099a0c7c06e816100120076266819f24ee00743d0881d0f1a1f7200ec57b092244ba004c20104ba00740df876710ea08f400281890bfa18b42dc8009037105862c3852b033633ca06ec00700be06443fe87ff10a5020e06e816105f2020c27c42f9828e407a0b0c0dd02c2034417c416182c204ac21083c089c315ec2848411883e1cec17d4161882e011c09588150e8a091c3b284110f3a0374256858709c215840bd84e7045a495c792816089c3011c40a87450eca091c20880dd025613848f08185044113860bd84ad09f613823b2c00f037e21d4634823c8e8b205426645118712094c3b2834c899b06144294113888a111c85440dd81ba133408980d10cee09f423f84170b45044e0898047099a0f8c40a8511078207b40b5834f0e861d12288c113008e13343ce88150a2200cc27c47d1882e0222288c5110c5642a2288c84f250e1f4428886e70fef067c4bc47458fee0d240b3c2e705f5044e20b8047025613343ce884f07c6205494387450a221b9c4bc81670db6044a1e0c19902f6058e0b183c090af06fc11f88b504f9214e54487c6899b15ec20b84cd1093001c06f41138842044a266c421099a3d0c2c4819b0e89044e089827c899b105c26647c7848a1f1c11e44cd8b12066c3e84221848a08f42eb8d0c841313341108208908f0c1466d4845889a3202030c06100ae091211fc1bf047d210e0ae85b6907b3d4c13c481587d2011a139c27310291a061e3824f073e372c40583470d0120e63188d770d9235f2318c6c50d9e35e22bfc63104f9066e2c38511057a1f9a0b3c57f0336059c7e88245047e044e0df8088807700ec5b6410b821631bc0898cb29053329c0868cde821704340858c6a8a2326d428889b08413082464148259906083464f481d88423af240bc57b0622121c8df8160902b2604373896484d309e4405826890274644711480b84fe177413c4809a4920c1489f8cda8ff715ec20b87fb000e0e3a2a1c54324a20e3a27cc41709f1201e2599251222a16da401c4a109322bca3ffc1631d520cf23fec0cb0ece04aa3fdd2510a1210846fa47f98942126454f47f78c4e496a217c43b085e325a3f7c497115d1fae2be8f328fc746fc40c45358a6a42423f0c2d105720b2c53a47cfa0fe41123e5c563209917162be85c48f931d0410e47c78bae18b23dfc6270dbd1a5624c86e68cbf12cc17d465d9b4223342f0d003214237f229bc3ab0abe15ec89786af0d6a39842828eeb0cd1147e25982fc83f707ec05e801a84c31d5c127826081bf037c0f244cd991a082c693448b9cc2156a023c04711e507e62f0827c81bb161c790406d8ade40fa023c587035e01b402384a90f7e27ca036c587035e011c1eb806d03f21d5c2be84ad0ac2151c0a383a90b0e) (q (ReplayFast.packedGroup 6 0x7cc0f8904d1f5a06e487c866d097d0df66718708865f0f341518fb503e237aa139d0570326097a0b1c0c504e5011e46690670e4e37f43468da12412053c80180d503c60f34023922903e2079c0ac8fb506ea0dfc87c8163017e061c197852b088e048a023c3cd0ac23684466815903c60dfc12a81f11bd6011c0c3423781ea48ba0bec6ad02f908ce1d0921d078e093c36382330cea0df490c82370dc90f0607a809286fb19d48c3434f8f3a18321a6c57d0e150cc61b3804e85b7159c16d4037941a0cc401b8209893223ca054c54d1a7a3694118897880bf105c501403780be0d341be8037015226f42a68208806f0df41a6833100be00dc1a7892e86fb0d34198800913290dde0cf897a869b00dc02f8331069a0abc1a680090a9a1b9c0cf8966869b0d3447a834f8dde15bc0cf88d8869b002446e433d92f634f44b343059a7a264216cc9a31a7a28b2041c6510caa269a02fc03700be1e7420b83a101060cb42af8dd50cc20cf2041c03700be1e7420b82d90a9a161c04184950932069c182856d0b1621b40cf8d5b12020d2402d852a869315ec838841f09663eca041c03700be105c2c3879d1aea14ac0418461067b107c2f242478b0e1f9a02fc41705b21534123805e8663069c01b42d9806e161c2be879305b2105c2958e41065a091c6ba432d8fd22802187c497093223c2067c3a9019d0c163a68946815702ac3db42f9874e130a175c3e902510b76368863085ab19c43df4193861e064a148c3a318a9038e28680e285130e2427e427f878a136213ac75906ed09ce1d587ba84df002450f413b879a04ea087c3b5021d00de01b8a0c84d30eac33a8504837f06fc4d94247892e12544ff4037806e1254121c417140108fe1d98984847b125c117c495045d08ee2a7839504cd08c62b788d10fe621bc8338dfd2412400c2c587270d1a053c06a85e683f334f44cd418d80b615ca0c1c3a71f5a1dba0a2c41713cd036e328926c806f00dc4dd407f818a3e8a02dc56700fe1d542ca841f0915011e0b180be806f00dc2a68a0c806f00dc0c189790ade16344368243146500de4dd8047047627cc275805b0f4e00dc507405b8a9a016a01bc3b50ade16344368da1031a21dc3e2886f1b4a350406d81790ea20e543af84db050e20b437582f1006d016e4f9823b1a823d6c89e86a901aa08c2023c0471366016c02381bf13e5011e4dd805b13e608ec15680470576268a023c54d1a820ed42b7858d10da36840c6814f01aa15f43ab8587008e0eac0a2912f0e8214dc35a84170a5610842438509065e46fc25980c124aa19a40fc8504828b011c2c688770f8a03140a2866b05760f7c1c889cc8477060c4bc4239857625da118c28d0461016e354878f034644343d9805b06f649f20a2c1d7028a04fc210913b147108d615689a68463336414481851a6108be20b89fe845b0aec51642098dde34f432c852f08dd060e104819d0306237a104c19d001208240c18f6484370ab44d14209833a060c47241ef8562266a0e9c2ad1351070615d8a2e837f0aec5054183837e00240c141bf80124a220dcd0f903ad066e48b92890307266c15789ae807b0754020803d03ad00d680f803300690456127811482bb15343f741178d26169a03fc75b23b900ae8f084e6803b257c4838e9b12c500264798047003a0e7c00483c7065a01fc015824f02ba045c1b88331008e0074309802a82ef08941058d3a822f0f1c1279079022e1a8c118416d8f9a42ba0b4c225042e34820aec28121860dc203fc047073e002400e832d078e00ac309905d049e08a40f48e1b20ee06640ae8ce28057011c004801d065a093c1cf802b00fe033e0f280d104d101fe01580470012007419683c7049e0e7c929807f03ca034470d80011002206203fc36d073e093c9298dc1078e3ac428380cf0c0608a40ae807f0b6d029e127919102d900ae023839f003a0f1c0158101014e05a40b6c24f102620f20b4c417014e0074015810101f6011c004832d078e093c1cf8169000e0e3c06581991f860b941b840a7803a00ac08081970fa2105c00e8047078e00ac004839f247a093c196836d0a8605a40038ea48057011c00e850700123ac4301802b078e093c1cf80850d02204c06e40858eaa356c2b3816c8057011c00e850700120cb411780dc803b007420b80070af6037a00ec417001200740158183010a44fc053857b02ee12248224085801203740428033203d060e004801d0b122024065881d203e03720bec6e30dc2174420b841f0c6505b6233866882d316240bb41198c7617dc36a86bc8057124401541178f9a0e7c85783ea80ff094c877402b805600240b480dc805700ac004804700fe1b5406e823b04720f6206ec119194501fe08b802b001201fc13a86e480ff045c023839f001248f401586a5230a467c35f8587235a0db43728ce304de1d6406e811900fe1bd438f407f8eb201fc243926480ff1a2c94382e900fe066208cc119022231ba06ec759033e35ec0028cdb19461704797818302f60f84699838f14921bc406e8427238214aa08bc009010b0c1408b8846805700ac00480ab02d900ae0158d9b1d9a00240cd8047001200ac0be80850f9a366c7668183102d05f60858d9b1d9a05f40cdc0491ab505f6766839f010a15fc13f8235079100ae004802b02da200c15a87f882db) (ReplayFast.packedGroup 6 0x67c4f9460f838e2372303c545219d180e34e89d4848f105c12345e78a1a286a2f2c2bb139917361d385cc8bc31a9422d827520fe3f0420491a28bbf0aec50e44e1857613822e0c19d0b81173638b882b23561ea22e2cda509bd16fe396878688531cfc39c8fc1085111fe35586e288bb4a1413a82fc885f159423e41c98aca0722214c47f1c72102422e416f82de0c0e181842f08610c0e2148435086e326a0b7c30319390206033816e80573b04015407d810201f400d430d818a159c68a8db90619157e2ff85b685f719d42af85bf04d21c4c17d45bf8abe1c3413442fb85f641fc8ea45898192413a048c0910c0e0a8a2a9c6ad10d114ce2bd91bf111d136e2bd85e088fb072430e447b881611f21c1c7310a8d0b562c080f523fd0b4e3b78dd50bb20bba0e4c57b018e116c20b81c8807b0eb42b38d6b0079068e1c482e3231102460d1903b1e6614cc048429181e2006a128c763235d086e3d48d5b05a63452108c24f07aa0eac049811d1b7a202c1408669214e07cc23d420784a2347a0f7c72d13c1066634987f0828b051410d89f0828b0aec0f7413f827e06ac513413f944e04fc0a2858913e628348a18979035220fc51885530422066447982cb131d06662ba83950d5a093c6cf82d5033219ac26d8207106220cc0f588cd02b2369417d8ce107060a6489887271d8216fa0ccc6ad07ca093c34f8db90c8e49b446587c500ea066426d90f906aa0a42108c211146516264f985890b810d6e1ad89e08b8326ec15c88f28b7f1bec37c4145944e27cc4d281a9028916e616288f68b2b0ab44cb45898352289a2bfc9f30ae72694283c2ad137508ce3ce8232887b0e4c21e43658f1e0d9209fc507144d00462b385bb027e00442c080c5075600942b987830d6a413433490c3047a3aa22b9c49308c6106c87c45078356141a2adc2bd12d1141616385048a870b1c4b345378c22263a218cd631ada10c464f44fd89fa27ca297c2d1130d12f625e89f28a2314444d781cd11bd144615d82bd11c9141e4f981a90a0d14261d482608a0f13f4515450585a2237227ec2d111e513ee164899a89f3051c6f588a7003513a6165898c89c30acc4c644d994420cde51a915313c50cbe7d1811d05463e2c0f88289017e0cdc7264227879a0cbc113436583461aac79987890a6619b41b286dc86a31ab41a844d7875a159c3c786a90b9a37543d986ed0c1e3eca02bc6df0e7e1ce402b82fa899b0da48b644c3a3be43e21ebca371f45032e1eb813119690046008800f019606e2245c029143d0be616f81491f4646f41b482f888671e4c30643fb8796185490e40c18eae0f54884824f07461a6c45880eb01823fa46fb43cf8bfe007a0f6c0c506d206f46dc8a6304a243e403d81ed12b5097e2b080c50752097a1d0c2df06d2448c0af8ed081ff051c1e7819101fe03e43d88deb114d0df64ef88b312490dee22883271476019476791d886930cdc8f842db8d3a294212fc147030e050411e8deb1d52347a11ec0f1045f01f4091422783ae159c356882f24fe3b0412b8e6112520daa104c2c7133d02a624e852c8053283401480a90412089c0cf822b858a27ca113c19f028a2392104c0091349051616288f281530674014405b858e28ba01bc6d7209900a64bc80370b0e06bc02d803700520b6c2a6830f0ade16344378da500120b645188083948e269201bc05b006e069c4f98a2b058e269201bc029198e00da02dc037005215bc3f5878f00b60024104405b805200dc3f5878f0b8a0d341ea856f00b6020c24a805f099a196405483b5106a1ee433540a9806e0d340a240838916269202dc0370afa056c39e873706f900a62c38083035e020c02d856f0a9a00dc01489f7145e125c8368d4110de21dc06a8da50f8a036c1638a351352024c12789e50f86274c0628db9059a264a014c05b047a00a2023c35524522662014c02900b602a44368083006e161c02389a513e60e4c0c6c2c70982277a014c05b015221b4041854d1b42400c06a8037119a37f43468de706f60a8c6c5824f20ce17bc9048051020e13ac2c383a10f52159c062825f0e06356c0c3918b1d16089c18680410cd63dfc6a28201045632e46ac8029192a1b242df843307f5020e02d81a700120c3c0418a2f11ee0b244d440838b0e016c0d380090a9a15bc2c6886d10de36940c6868705b2020c3d08d80815315bc2a6858d20da08ba02dc349208228cc054856f0a9a161c0c6886d0b16016c0bec417065902a651983490a9a05f405484c282fb0d242a684c3092a05f4266c417133905f61a485870f4a00dc062825f01ea1ab40be82a30456048a261c4eb07430f0c2b7858d10da21dc3e2886f1b4a1ccc4f986e914610d2651981a7006e130c1a484950932105c47343498b0e1e746ad83c30cc20e8490e856f0a9a1634399806d10da1a3406a83490545130e004856f04132694104848b8dde28c2237c2c1132102a624a84170152280a233c36d2439104635391d0831b233483387271bfa1a346d0900301aa48240a7818c87d70f34750437189d248121a4c3711e420d221b8c79d0c9617940f981eb06e10f8635385de87bf07d4151425f849e097a184c3cd0752093c0628dbd10160a0467186a3222d060e2b38d5b0612060a08ac00102290f664608d3c87931d541d683cd05be0e3c12a8f730ace))))) (q (q (q (ReplayFast.packedGroup 6 0x4481a81951882159422d8382838b0f4c1d28f73188245042b38d150306116c4134165841227a20afc6230c5216da045c2d3002240d400e84eb0022067c04583a507a6052404e837302620a248db8f73053e0cac152408b833a01940cf83a5003a13ac00883d30b0e14945268c4102be02ac296886f1b4a071416f81651ee6022c120c56b09d6060c0e3850500fd07161b9914b1aae329c4148e7882bf06740cf8f9523fa38cc0af8ca710520dcc73c8d56823728c451585c91419019615383b30b0e0df400e84eb0022067c3d587a90206067408d83a507a632d40658f73071e10cc12a836b07421a1418085ad038a075c0dc8e2b00ca0902153c011020600442338cb509963a0415340cb87120b7c06544678b0e067c3d4445188a21b143648d8288a336243678d8488671c543878fad214e47421e2c1b921b60c1a1d9c0110b0e067c90087a886fb1d5c3aa87a0848b07ac311824482630e24098432ba1863a7a16dc7cb0cf216da169c10300210af61ce846684770afc4c54113874e19cc8d587150e1e1a8c06182a30dbe17f47d640f78b0e416201ac25518e900760088a1f00520f4c29f8f9501ee47f42d940158a1a281a008c011003a26ec2e08015006a069c169836705be0f14275834f12f20af4436823b02261e9c479869514190b4e1e28367034e0b7c4bc82bd10da038c16982f904710b4e50a88eb2182286a15ecda109ba427c47b40358022390400a8011003a26ec2e084330069096e515906d141900d60d3803480ff0b64505403584720d9c1ce80351a3605241448f01037a01fc4bc423985a6096a03fc86d10de36846d2909f11e2183c47a4035847621b46d08979213e23ca00ac011034e17044dd801d00220af403f803510da230427587490ad6005411d825b12f20cdc2a7858b11e6199478f850b0a9e423c4d2839b09bd00d66d088cd04720b6c4be401589d605c41ce85870386192c3ce8567002a1494526876f1e4636446b4870f1f6610642fd8035030a361c653832b163901fe0d3807e869727848a98a3280ff13ac2b5858712f208e46d0886d01c60df41a5842f211e01fc12d83b307df28ac06b88f2876728b425088f486971534187858c85a728ac25088f2857b0af40d38010857b004472085c1003a004428989bb05a60c9c4368da104720af2193c0ab04b50b4e008801d1376170428b82d3079613ac4bc82391b4221b411d85811afe1dcc13a90bf00a50b4e28b856512f208e46d0886d0476423c7d1814907d2160422d8275208a014c38c8409063246a4721425b8ad616342a78a308477038c2b584eb149a162c2a78a188473424c05688e281e3157422d80f101da223c23d801a83c31d5c2c08fe08227423c1f6836705be0e747d181491f2a3afc05d8f01000209fc7368e6904b616c47cd8451064e0d2c36f407f9f2a05247d1839d1056481c38b80b307d211e418c81d109ca044c294401193e600744dd85c112f2004403f84eb149a0ecc50b8a330a962612008c9bb003a00444f981e100ff0ae447982ad00fe26920f0c3b30ad613ac52684d71462153c0f0823b10de0d5415982ad1b4a269493691310c8e1bec2e5898e83db27548a989f682730e9429c4011803a26ec2e082b1002227cc1d9858707ae08e415d8653142a0ae428688f11a6e13840aa81ed13bd0046158801d137617042c383d70ace19a40088a150a96038c28684ab0eba21bc4788859014603142dd8a0b040e04e487c84c507de08f611e89fe8023161c1eb866905760efc2b383a309d6161c4f8884d13d6152c07184ab1a6e3f343ae811710de028c0aa80d511ca27dc42c89e913aa16ec1698139002213141f789e6838f161c4f8899b13ea291c25084970a9e071c47289e911921b0c410884d0b1510be4ec915314210df64ed915314350ca669b815513be27541638998856305144dd401d803a287a157c66f0dc90076340801d034e10ba025ca2d0562269a00ec42f13761704025801c8497116c2bd9045083e091e7e08e8e809700a40e189bb0ade39042bd81db00960994560858b10da197447b404b805200240ed81c30ade15a46d0886d04961d74016854f055e2b5200ec687009600a40ed801d1582091c2a7854b0ca643045aa42478ce2091a00ec0290d0e076c00e854b04ca105c35a424b8012255c15789a4803b012c34380290aca00241df856f0eba162c69b886d029e105c4668007003a140c46e88f704960e6c194837c8d0f138c00486a50d0e152c20b86b512a20ac448f46b58ade15a46d0886d0a5a127c2508b308d4b138c0be4687809615bc3ae858b10da233447b8e9b12b9012e01481db005215f402580090ade1a1c2a78417065a1d742c5886f1b4a23740e3895c8d0f105c19690b10eba23d215ec977057a2362340c5c112f118c61ce8630885f287c01485c1143e410410a842e8cf7152c08b46538a9e152c5a7442f874a10ba0ccc65307360662338c4a10dcd19b62ef89ec8cd308e44b746618d961b443f8465f876a0e542b7854f03c2008c2d2876910de130432b8da50eda1bf43c045cd8516173223ec5650eaa0eb423e46558d8606ba328c7d922263f32318c36d2331181e2b788df137226541f389bc8a070e741e282df08a2181c2814625858e2652310c5410aba189427346158a1645ec78f4613856223722e0c5c10c23) (ReplayFast.packedGroup 6 0xf341d38f7303061ea40d780b706d2030c4bf81571335030e06182bf01d70b1c4c640c3930e0b0c4f840b78eaa0e9c1f5825505be0d648ef81b9023a126c18340b3803a0154014817100c200442c381af016620ac8ca80b6816700a452680b2816f481c7d181490e2e393408e80bf068e1a142ee8319123240641b940b382b602dc55180b2816f25bc2a1897681670ca404ac3b507762752045c82b0022122c0ba803680c3069c3bb88f280ab0154361806080f7106c447406180c2004402a808901160e94063861d21f207c407781070b0e08bc295832d198a337c69c809503e203bc151813b06d201ec2ff87c6812b025431a8d870bda0834441408b80c2004402a808901160e9430e90f901de031c11780b301de01ec09140b3865a161c29583730c6a355c6c382231532029629b898c8117069c02a408984aa03ac22f80b70149018602a801105aa01542c381a70f51016616f839d06f50156030801102ea00442c3801d035e018415e80591056052402a808901ca022a044c50b0aba12b48f58f85011e18d4085898e80ab01842c3801d035e183402c8fa301763e540ed8a1f0e9205c4726801b083614a402a406180b2161c00e8011035e0f1c1ce837d07d2018404487a0811723cc4d28a2b07ce28c2044cfa301763e542c086bb147e12c400d884b07ca0a22030cfa301763e540a492070e2e02cc27191bd0cce11e418c84e512060b8c0d181d10a52057c0304059802201640ba8059003a00442c381af07d20e744558f95011602241ea82df0936346c0f3813b099a095410788988113161c00e856500b206bc1f488ab073a0044044858108b6132c0f087071c3e04bc44c40898aca0164008857d0111022e2c3801d1f2a06bc1ce83e900b2004404582df1a36476412a83590985022e2b2805900221604044c45b0d76393a02cc01d0b0e06bc044860d0b0e1e84045837d01120d9c16f801d149a149400883c7073a3e5413f82550186079c09d84cd029e016406a83af1b2e240c3b18d0b08a225dc1d8816b0315016600881e7078e133409d858704fe095400e8367149a14941518dbb12060c5c02c817b031e23641d888f6818709440b440898116022401b8a1e8113161c00e8f9507d21e841be8011078e0584061858702c23e541f487a106fa00441e3839d02ee03ec08080651206095c3b18fad032210640444191848a22b20bbcf95002247f415186b90d663eb4481805d083608820b0c5870f42158c00883c7073a0fa47ca81771ba205820bbc0fb02020f120b0c2a3053e1ae435983890379030e0f481eb018647f4032890304ae3eb2045c011073a022c2b28f9508b603ec080816121f2436c3aa87590eb6000418d91e7233a1c6a061c3c7073a1e1414e81eb2186030c16d416b8a962d420b0c57b08b61f8a065c1591325022e00880cb0c1a0af48f7801101960af4306817d0d1a161c20b852b011e20a404540cb8022032c8fe8f9506da058448181e90546017420b822082c3161c3d080110e2a1c3c0b0878b054607ac76c41618b0e1e8438a80110e1e4732065c5870f4200441e3839d01960f7433c81a307d246ba065c5870f420df400883c7073a1c5438780cb05be0d9c8fe8307219a06e40b5816081970fa42c387a10e1e1c5400883c71f2a05dc06591cd0f160a8c0fa8ed882ef161c3d08011078e1d8c8e5838902d30c1c895415b805228744f682c71341049e09389a882af0b344d1412794221bbc51a4111849e033a085c1691955040e0bb916e81fb262424189d6813b180c4fb408b91e223dc47588e311ce152c24e880480ab00bc6c8403789d61d240178036803b067400e40378b0e14945268d90805f07bc519401d806e00bc00e84eb031200441428587074a022c18f809d0a4a293462083eb04aa040c07e8191052e0a4c87c8cf51b1a34e467385f100aa049c0ab410389d6161c04e8525149a0b8408183492069040e1d28c4107d609541d082df23d20c1c6ab8371021639e4653408b805e022c01b801105c20074275810302b63e8a081c8f30206161c2758a4d0a4a337c0888d7482630f847e085d30c3d00de098802f0022161c0cf8103074a3ad41f5825507420f4c16f8f7305c200dc0fe87a4806f159c1e482a30d4e00da0adc301206904c6017808b003a00440cf81c5033a040c27583d3082204c42c286ab02b632d486982a31f6a38341b189030452198a098c4eb0b0e1e9481a856708220e9417083d3026242e41808f730372413436b90d283fb1614355815b215a32d20e2c02f23ee00420dec2512099065635383de819707f41c48255060e28e2045c02f22320042032cf951f8500be008810300220194045801d09d6161c1d2819d041207142b08fa3029200bc3ab85850506412c65a80cb04c21ac435b90bf06021d2c85b87110c4100be0089035038a00742758011011608243a48d7302923e8c0ce83a507a604c40178301049e379c0de829f04f640bc18d402f80220074275808b04120d8c0e281490ac200bc2de800706c100be176801100ca022c0ca81c509760824100801d09d6161c294842707fa00bc2f48a3e805f0c540178c26838b004404581c50413422c1d041c580ca007427585870a4a29346208011206a022c15e819d074a0f4c09891411ee6071410483271b9e0902104c065003a13ac52685870a4a)) (q (ReplayFast.packedGroup 6 0x159c0c8818b037e02d60c1818f0ade041c2a689bb02ba0ab44d180c50b7602d403580cb142a125411e8dea80a31a3c34886c91b42030c2c78051021d06464f98a0d13760ab44d285670052161c06286750e0616ec13e8e8b1c8a3ba423482fb149906367ad89ba82bf00a450e818d02bd063e0ce8978831b186c510418b93d226bc0ae89f0830700a44db8a1d02ba057a0bdc0290b0e293429287a50d16363c3d68a3082ef1ea41b7866b005e357a0b6c87d04c505ae1ca872482d302d414840e18a9e1d441da856f02f20e446a0858d050e21bc43b83791b4a1f1489882f11f8901463a9805102f213c40a887290f82115c07087df049a3e7c72a837907e206d417885ce82630e542a7856f0262182c42d4163805227b20b0c6bf0a2102161d48084815f0cec05740ab815604fa0afc0291411056e28583028133157404c40fd876a03f20accaa3027d055e3d3813e816b02d410340b18aea185a057c389067d000e0588003015d052e06188c082870f0c7e684ef101d04e62b783e70dce185a087c56d021d01ae3a983b502f2038c255850d10da14c44c284f30ed2169469b845508ae01442f7806a8263153c3304127875a0a2a089c5a101c5043e1db826681fb0f0c1df8ae4818323443f9886f0182162a077c65901cb230406180228197350414684068187368446680c1881e482202ac35700a901ce34d837f00e502fe34e85910f85029e76c8644814b21b443788cd1b4a1a7409d40998962078204ac0230cae0262048d1cd10320a92045c3b5072615bc2c58267011626b4436408b872615bc0c6858a80e71aac3c780910285018622d8d2280b3131c819405582aa043a01bc5850aaa412a00ec0550022013c00e83cd049e09ca00ec04f00aa0e8c008824f003a161c039808b006e204406080290f4e03941eb87090c8e018404a805909b220d41ca8761118223246d088cd1042163c2c58e0b20ce044a030c02912ea25bc0618060806f0154008804f198e022c03985870f56015400e80a5014e0f5c01b40a5811601cc2c387ab00aa0044027824f003a03246dc8373211e03bc31a832d0a56361c6ab8223014a03f2045c0550022013c0b180550022013c0398cc70115029e014807300aa0044027824f13da287416686191315022e02a8011009e093c2c387a9061901ce0d3804e80c325f4236896c809f004402a801d0b0e013c19881ae809f00742c381af00aa002413783a30022093c1e3804f218605b4030907924561a8c67191890e9200bc45480fb07d207d4631807280c30154008804f06da488402a8011009e0f1c127806105ee0db41378009074600743a4802f07d2029c0458d25195e08e410b886d01962592030c01d0b0e06bc02a8011009e0fa402782bd0221015602a80110e0a018203fc1f913d1018603f8029003a03940308011134a02fc0988979141a28cc5188d3d0dde1264460812711e504c600e8131069625e2098c07f091502fe03082f900aa01fc0308029003a00442c3874902e235cc72680be824f23346d083cd02b2078c14a832e817f3e8c3259207035e3ecc05f811d0329018602a80110e0a018206dc9a1087a2772030ca3300aa01fc0088285003a1afc0148a4d01b6049c4f98aa3076e25e403083c90ed23bf47e682a91a6d018601480610a9a3bf40178a1e824f01fc0148a4d00220a1400e80550d7e036c3ce834f006e122a089c5e71445030e4b9850d12e902660bc858b10da36841e187691dfa400c90486390bde1ca427885a91e1a02643da407f803a161c0898655022601fc02a801101861aac1a6905b0f2e3c7c29d81310e221852061c58700aa044c061807f0a1600744bc8a31134a28cc2a7839b024e3c7c50f84df22a636942f589e0824f161c0618a310a9e00744bc855d095a04e46d28126827323443f984da824f0524881411380fe05f452640ef811204e406390f901de08ba03fc58700fe007432a80550022049c355807f0aba0d34318905b07da1e5c089853b207619bc0a585f91a2638341fe814909cd052e3cb847e824f161c03f801d0caa049c2c3805500fe030c0a581db0696287a0a5c01105be0d9c0a5854f146a039c8ed414b86ce0b7c008856f0b1621b443792291b4a28d44d490f10295049e00e897882271aac1a6863120b60fb43cb853d20761b7485990bf1a25030e1d381c30b9901fe02a86bf003a0044142807f01861c1406dd0e512f203942c58a3310de0f0c6d287691dfa17bc51889a50736008c3af864d0b861b02061c05500221c14275807f003a25e451980c313e6285c518865f1349030e03f801d12f228cc87280110ade162c43688cd1b420f1c0ac81e3052a0a4c7ac407f80aa00440e1801d0b0e04e403f801d016f161c2ce407f8112044c07790f880cf28b44d382c713e90186014842f141101660f689ec80ab007402a802900c21e9c05b856b016621bc6d28059038e01fc16389a701b6267a02cc05500c2007405b80b310de36944368da10186424c09d82df00220f342b5836709ba01640938a11034e0c3a02cc05500c2007405b80b310de36944368da10186424c09d8367074a0b7c2b580290022346c1fd82550512016444c90f900ce33da09dc9d9133234f44f140c3867a25c205bc02912ea282450e89a1039e2882059c56b04b5018600e805500c202cc2c3801105be) (q (ReplayFast.packedGroup 6 0x287c05489bb002b05642cf80150eb902a60ac80a9078600a450f88eb11be14342d3828d1f9902a60048a11137e167c47b4031806225dc05480310ab502a646c8031803a26ec0188051218228aa028c009146500c646f88e100da014401888f111da15bc65688d5104202cc2a581db11da105c4a980a9128102ce08b80b303b623b2059cac111d900c6036805108ca036c47a80b30007153c08983990ea60efc2b78179195a1a4c0cc88af022e234446988d5119a446c3f8849d09de13b46d2815302a2050c32786490d9a1f943af80d908b21ed437f87d30fb61ef442085a900060fcc2fa828f03b20de47b382f505e600c206dc8f10146184a036c00911ed014602889bb0b3e01b48608a0a80db167c0048a1080a3237c00488f711e205744744009803a00244e7404b87ce266a004c06d001201444d2804b13e6011c15682d5137501b60368009246e28ac02584fc81af1414057c8f1006f0b144d14009815e1d5c1d48009008e187401b81c9143d00de0578a310012011c06487570226035c50b4009815e0ea4518839905da012c004826f11e615ac08989f3142e01b401b811b0d063ab201bc585028e012c4f9858703ca050415c89bb006e14241a0851481af16046fd80de815f012c0578047134a0b5428389f2815f23cc4d2804b045501b6820804b809601b416a804680db012c0368009073e132c35d88a9015e0982036c19f0096482c03640b5803a27444cb88e1139a0fe44b5406d80da00a405a8a1e80db012c036804b016a287c0d890f6816b39044798a2b016a031616489a6816b15ac1f389a480db093c1cf83cb0eae03a426586bb11520c940b3927905fd012e28985c11376012c0d38009143e15ac0088e410eae01b405980b501ae12844b581130c360e644b9897110b615840f280d10c8e160422d81b6816b069c47940b38a9e27344788399016501b602581a70012287c7208a2d12f623d484f86711b42055c872886d01a203cc03640b3820e27344bb81130dce02b43ae8a150156127c3f9850b0b8a27fa025c19f1c82069c4bc86070096069c1f7404f809e2382052cb2509de31c4678821319d9025631382ae8127158c3aa923908b61084299408b81ea0aaa03fc87d0aa501ce064867f075636f202ac1a700a901b66fd8a0280ab007402a89ce80d7011c00e89bb148a1652033c54f0ea215ac04a4057948a074a02ac9f3008e067402b8067018e0e442b585871462044c50b897900aa27841e884290ab1019e093804680af27cc02b8047146602fc4f0826d00d5015e4f989bb008e0ab452289a480a31624023402f831205c4017874919f205544f04047834e27cc00e89cf00a2019c02b80f7008d019e2458391031e15bc02a89e100ae019c035c9a5057e08dc4c74067808e331c02b405180ae063c1da801d0ade00a403589c71396153402889cd092e41b4163806d10da265c06a8da10126424c4e0405180d6015c00e8047031e01440338393132d01ae02b818f003a011c2b780290722019c0358a09141601544ec821102c901ae0c78047003a015c1c8806700d6125c515406b8a9a063c023801d00ae0e4403383b50ade01b42c680d510da21dc6d087c50b1e3f140a7835506ba19ac1088f4901d625fa033c3b50ade0d94335807301aa40e202bc05700ce0074035406780ae019c0c7856f0722046a02bc029143e00744e78573031e15bc1c88055008e27841e880c50d5233a402b830a80cf019c2b9406b8bca26ea033c18d00a312a4023ca3313e62834028801d031e01ac02389cd02622742023c06b00a2055c03f818f0ade0e440af80a50116019c09882d9008e2302052d153066e04c44ef408b8722063c2b78d9f1b1620c44368fc520da0d744c6406b80a2055c03f801d031e00a405289cb13a2454c1ca89c100d6022c1ec8996814b01440ab807f031e00a40528a210166268406d8237047502ce0c7802906121c244ee864702d502961c8805102ae01fc0c7856f22a601ac05980a50276052c2c540b3831e0e440ab8237134a022c46082bf0609022e061922906aa043a035c05102ae01fc0c783090e120cdc32380e524d90146506818f00fe00742b780290a9a01ac02889cb139a454c83689c110da0f04061808b132d01460c7856f00520e440288a1d20da0b1c43684c11342362c4ee4051872215340c78051008e21b40594047a2a6030c087808b008d01461d6818f0722454c2a683c3050a15bc083825d018a0f046de89df0c8e125c836806d0e661e1c436886f00a221c2035c07f0052287c35f854d031e15bc083915300d603d435689e1044e285a03fc01d031e00a40c8807f1422288c4df89f713a628d4156811301c226a450d849504be281203fc19100fe062c0df8183003a26ec05a815d0ac2273451680cb8226285203fc19102ae063c07e801d019627a40b189c3135e27d4089839913d605b44cd80ef00fd05b62b089e90052051c12f85bb13ce050424a816902da1cca065c19102ae00740c78029019626cc4e38a09141e0ab4089823f133e281c287825f13f1032e0c8818f003a00a44dd80cb13962884156880d01c226842a884951426097c4fd40cb831e06444dd86bf02ae00742b78107055a05ec4cb80cb00d612544e4825f138905ee0c88157031e26ec156823f134a064400e802902f6097c78f41919466) (ReplayFast.packedGroup 6 0x153c1c8803d005e1afc0068003050a00a450f80bf13b212642518407103621bc39587291b4a1d7c0168760802b002401e801500a200344f180bf143e012c00480510ada00f400a89e30f8602fc41b8821143e00a4017858d083a4392004c00d0046287c02b8008804727cc3fb803d009e0142004c0410a9e01442b6800d020e1634004826f13e6067c023400990da2334020854f007a00bc35f805100060a14004869d013a067c4b683c30045012e24f805e80830054518403d801a00f4042803d00a20034020804b143e27cc0cf804700af127c12140478a9e011c4d2404b80820e6401e801500a20034089804b0932127c50689f3134a285c0cf806d12f223040618066809701042a7803d00a200344f989a5033e011e09c8978808300f400a8051001a000c4fa89a7033e25ec073846e807b000c018802f80a20034083803d005e010431b80bf04de035a017c01500a215b4006810700f2011c017800d00a215b400a8079008e00f402589df00ae127c4ff819f12ee454c20b8a1e80af0054516807913460034028856d008e000c14280b100ad012e03c80510ada0034250808300a2005401e800d0942012c001856d00f2011c1e389a713c60e5c0358a1f033e25ec0ed90e500e901ae028803d002a00342b68079008e0024035404b8ada012c0af4079807a0054028801d001a041c137808b094201e44e889c10a9e0ef42df408b801a041c137803d00a227c44ef915300ad01e6006810704de0054028856d00060024250804b01a201e42a7839910b61634323886d1b96233404e4079801a041c1378015001227d4035c33706ed012e2b681570b1a21b4466869d13c6186c4ec4041803a0b444e6403d808200f45154041801a01442b680150082011c001804b0942268c0cf807912ed012e00680510ada00540208047009628b44d1854f0272015a025c00d00a215b400a804101060312023c9f5009627c2020c04700060f341d4824f0502079406882791016000402088010121011e00a8051001a041c00181570156011c203868d00d6493406b402f833e02d200ac01500060034084802f010b0b144d24015805e014400e8029143e005402ac9cf017e278200ac051005e003402a83ad0ace0052039c2c5059625fa00ac3b7003a000c506854d09320b1439989a50d1a0052035c2d109d101560068107005e0074001805500e6035c1ed83cd01fe01aa039c02f07b601ca035c0090b0e1ea468a821b1f4e093c042402f80d600bc050858700d600bc0e19145001900be03583ad001a00a450f89f3033e1e740148009011600bc4bc408b80061e74119923d134a0b044c7406b80d628aa03cc0e705822632035c06b00060034084876a80eb09246fc407380f20032035c055008f011c5154057833e25da02ac029143e014400e80090b0e05dc0cf8979009f454c4f040478c22003408380ab00a2011c76b800313e6269407382c3131d011e0288979000627cc0868a0c807b0b440064031875201d4356824f079a0a046e181f3022a338c13d400d801a23cc0ce81a700a200c4023800312f227cc50f8a310262022c5154031833a0154515897913e604c4518400d800600340188047034e007403989c3132e00f423e89ca807b007402a82c7139900c6027800d875a159c0048587001a23cc02381a7018e187405687a91bf6378c2678d14801b00344798597008d00462bd8f590202004200ac67504d2093c9269218801b0bb41d6856700060a14004858711e6011c0ce81a7018e187407a858908fa1ea46f1877f134a00f452685251a3a38d47678cc519be06cc092800d19e900462b2845b042a46fc20f8547019a12cc12340038b8225e44dd805701260054008800300aa00c400881a700d6270a018c399008e153c0d384030c8e1d846d2880d046227b2001c0a9000600c402381a703b619b2018c3990a9e011c0188da51102100a054c5e5034e270a001c3990006011c2a781a70806191c3b08da5101a08c40604003808e119408380030195015e00a80a90012069c4fb8057008d024e00a80930166011c0638055008e107406c40b3802a02dc02381a7016608b205bc047034e27d4059c0a30289024e0288015002202cc05b8055008e031c06c8093148a08d206cd239144102de02a80b68167069c00880b301b2011c2ef847d045903660d380b3016d03062c38b23163e213433d40b7808e159406381a713ea27b46f1845b0af61d540eb91bf1c6902ce05982bb142a152c286823e816713ac2c3884d13e219ec4f540ad818e19cc1af81d721e629ac71c40a9802a02b40d380a8815b00240e040a9801227da00ac01512f100c62b780c0802b00544dd4023873215bc436886f119a030c6d2877d0ef6008c3af872b0e5200b631c87011f41005600a8031003a00b400a88f3139e02b46d0886d01e61fcc6d2859f141a01b65188a010a9e0e644409094805b00b44dd4031943e076c014402d806223cc2cf90410386283200ac9bb006202a40368051078600542b2856f015a1fd446a877d0d1a00b40598a1f08b615ec10a9267049502ce2758a190a9e29343ae402d815a3684436856f01c600b40be8a1e802b26ec0148015143d01b605480b700da02cc47683c304ca255c32840b3803a02ca05bc029143e0044059c8eb11c2044c47a40a9815202dc01840a98052)))) (q (q (ReplayFast.packedGroup 6 0x3522049cc8b008a350a03ccc951a8a01446a8406781ea41ca030c0670ee5012e2ae802e806f077c054402980521de401b80610f46012c03089f1005e06a405180ae806f018402589f1035223c402d80368053000c01480618356012a014c07911e2012c2bc802f01ae00a406a80d103ca0ea40cb850920de36f4876812d05fa09d40a64021828a00844d7405b805e016c22d906303ca03440498d191bad016e0178577109100a60b088f1039a27c2001c0e313ee000c02d89a901c2041c0178029145e0aec03040e181c627dc47b85f3005e016c52289a880c303844df405b81c627dc02d80e313ee16e407189f700c20ab44df40618006018401740e38356000a070c02f0aae23dc06480e1024615dc22d87ed19de3a1424986b908b9038607a88f681af03bc06b84fb11c9036e0038db681ab035416582cf13e10356297898c80e701cc4c382c1133502ee23c80ba819732f4633804d197d02ee36d8022816f041c3f0803c816b0174711409f8ece0c4204dcf631c0e3f7c6eb40298cee00a203bc60104b101d6376855e80cf0f3c3b8403d80ce01d4486803d124d01d6065817e80cf2a3c06588f080a310b4028406588560142027c43700a1013621d8050808b10e40284041886a014201ec2b50079002e8ba800a806b1b54020402d8702019a006c02f0002026c2f1860900160034063812280430514312400d806a061404d802100020114016860900d20ce42f1804f0aee00348398415004a124c2a0863d0b6e0b9c231801b00ca09dc1a28405009a0752032c2e70bc6011420a82d71ae63a2c0ea8cfb06860132012c6df00ae23c2006c021009e15dc2f1804510760004016843f0b3600d404d860900d2003401285b700ea46043cc806503c101d630485e3004a16dc0068021009e15dc022883b000200b421f859b006a026c034879f003a019625b81fb1ed100960068021009e15dc2f1804510760004016843f0b3600d40c285b50c76190c7dd800100ea0b9405a88e511be0ab484d88dc801b008402785770bc6011441d8001005a10fc2cd8035030a026c3048415001a01943208e3f004a1a8403b8e2d08d501962db84af0e5d003631d804919921b5c00684af077100d604d8021000201142f18065005e1824005806908f2048c01a804f003615dc81984b7009241ca032c09b008a01a419c809f052a0a6c0178001213647f40328ede813f00bc02b80e08137026c2f180450002008414e809f0526039c7aa88230c1216dc40c80f5096e0074027409f81360a640738f55000201142f1860908ea025c40c84b7026a02fc86683a51dbd026e000802d082e039c04d80010bc6011419c8f55017606143048069012e027c076801b096e02fc2db89111dbe18fc13f82b0813f000402285e3067200b401080e71eaa02ec3048097091e12440c280d5087e01a4027859b016e006404f80f909721bdc2e380b512c22414496893d0fae0ab434989231e6e23c205bc04f0036041405f81a51ed1026e022833901ce3d5405d8069016e3a3c04d811d0036068493b40bb8aae11d405bc4910dbe036a010c02f0002178c0228609001602ec0958021045201a419c856501c641f405b8015013e06ac07282990afd038e0008045005a0ff42f180bb06720754071911d03c903961d28193030d038e304800b025601a400d80bf0256124479b848f003a40cc06dc057009502fe25b84910e6902ee02280bb005e11cc23b847900d2026c00d8107000218242f180d11da63b7c86d80db002a04dc0d08491096e1e1424040bb800200b407285e3008a3d5409e8f5501d2008400085e3008a182400580e30452041c19c907d01c203ac0778015091a011400080210bc618240058f55017e0ce4114907d00d23ebc05d8181019a3b4c86d8a3c81df035c4f840eb83560052074c0210002178c0228609001608a419c82c901d241f44d240e9808a00042f180e30672015c0738f55020e01a40ea81fb04e209ac2468faf096e04d48e6838f22aa0582073c001005a03961fe802e81c711e401740e18dbe41cc02540db8266025a06cc1ff0849032e16582cf056a2b8a046c013002e0232011c02308a60142062c4b109cd030e2ed8e8680c315dc03040c1931e0d6c4f940bf874e1e6c3ba40b7874a40c205ac3e3037502b6263853480a301440d580ad13cd02ce22d85770d76132c249810120c102c600380df005d02b6056899d058a02c2056c0b1015a27fc017826d057226c2058c0b111cd02b6017800700a215dc06f80ac816306a402840ad8d7e06a46d940ab8b5e29fa054c32304160c82050c44f0406110a00ec55708b6007204ec3a9103d0266522802e812719f41ff8ee0800b001410292711905024618d82df06e5022e210841b0a4d020e0388698801b00342db40798352012a03ad09503b901b603884b880d7155c721406787160004189405f813203c41fa405785ba20e436586d31b25015667f820b18f1000e0018a2880a3000c4fe404f800623ba025c00316ad011e10c821716d901062e88f16807b0adc159893a805f000c09f402d9c2a0e342d140298192401a011c16f02b6008c218842d1ac9008e21c8d46803b15dc2a340158006289a006ce611dd5002622d8fa8800700744e7802f000600340048a1f00231ab4008400980a200f4004801d00a900360288009002a) (ReplayFast.packedGroup 6 0x3410080190056116c048851910a200dc01d804f18f2037c04d403b9a5e082c41240378a3201041128824805701743d74019806a08046f180b5003200240688022803308042fd805e800b001442886d300a9002606582010002022c006845b006a002400c87af087e00dc015401981960804000808b001a00d46f180591c460282004c00901960034100921b006e007402284450205002606582010002022c006845b0012004c00c8e230192026c0504019813e10fc077400984020004045800d08b6024401a888f1d1e027c061843f006e00840418008801b182400c803301c20032019d17507fe001a006c019040211346e8860908b6007401d83ff0802003402984b706a10036100844d0066044400680d6807700ec006820100d20064019844d17be132c021887c801b080403480190f5e182402f800d012200d401d82eb009900ee100806900321ebc304805f08b600d421f803b00e221f200cc201006a01a4304805f1bc6011c22d801901a601c443e8447001a034408540479c46008a00cc06b0bb216bc100803300d200340238019002603ac3318374808f080400080351bc6182402f806908b6223c8b4803b00da007201dc0470076089418e405f81f23a3422585d100d500ce10080331f5608040198609006a01ac6f185d11ce2174402f8091006a013405d8ff080bf01a401a84490f5e02346f1888f011d00ce100800d00d200d409487af1bc600cc043803500d21ebc6f180330faa01ea006c00d00b1010e0488035009a076c00880430f4501660358fdf013d005e83080171b29011625a80f4805b01640548067005a03c402291ed005e00d422d8e8280b3039c01740539f82029a028c0cb005d012e02b86e2808b02ac07890be805b01f43d94021806a03f481989330042004c00780828057020c00e402581fa1032010c4711d8500260038008803f149c000c0eb003e0dd41d28149000202fc2fd8e8d1e06014a00fc0bf0002034402f808f0bf618cc03f814923f100060688001017e017c04780c7009603dc43e801f00a2030416f8021070e3afc26480971902037446d402185be21f442a916c803f016401680bf00be023c00080f7018e012c0a4801f004218143918f9b01b200aa010c01f017e017c00080d1018e0084047887d01ee001c6b98fa306e600942a483cd070a0204258801d12b100961d281491f460b7c025809d0172011438c80db208a151424484610b6e108c27c8333071e39a406e8024808b012c01580c500c6206475e401f817e017c047800101ee0e940a48fa3005a0dcc16f80c710fa008402580770c02121c00f8353070e13442a380651fbe02b4017401f81560cd400f8f9b1d06094c25f402d86e602fc02f808f000203dc01080d1018e05d41e8893121ce0bbc35780751f4605241d2806500c2072c736400181a203ac02f80bf00020dd425e808f0089000601784d5098e00041b9802d003901860338060800300bc26a84c709a60b7c082831b00020072082c381003901fe25e804480bf00bc083802f00be012c6f1405f805e041c05f811d01a2031c010802f00be0414005405f8c6a01fc02f8f5d023201aa083cfab0016034401081058bc21b8a07fc4f5003903f6874801d007e104c2d785ab0b0612e207cc5fb0196116c3178fab1e8103de25e837500a103d6258852681b3018c06c40f3890a214463e40a78b6e1a8c05340939ec63d5405e8edc80f317ec03c401581260052035c06b0029026e04d801480b7016c00a40b38166005200ec01d002903c6344801481df1a5c00a40e987ee0052073c1f70029039628d801481c741cc00a40cba0c60052063c51d002902fe29180148153148400a40918aee0052044c79b002901f63ca801480cf15e400a40598342005202bc79f002901362cd8014806b155c00a400b801600a2010c5930029002e00a802f006a002c839806701121afc02684190aae047467780ed00c6378c200801b00ae15dc8ba9033017e0082026c015005e155c0059073006a04746f1811f00ce022402b85770d7e041c02c80072066008403e804d0d961b4c6c2804f19510136065804d1a5e35e444f8c9e80fb182428f887c809b1b246b8804d1941016600a802f08b615dc2ab805909ee00bc205852680170054017855700fa33bc6f1800b1fb90166003805880171804005407d818e00ba03dc121004500d600a802f006a01f42bb845b00ce01ec00b844908823fcc03585d10152012400a85571d92223a03ec6bf00fa17dc03c407d806a00bc033c067002900d635f807d0bee00d42228078806b005403e8577005e414c04880150892110403585d1015200d408c4091802a00bc03e85770122414a03ec015011200bc2ab86bf00fa41cc2fd84a5023a001c747801d09660bf40104089835a005203ec02f002a41cc220811d1bd9016602c893280f703d4044807d00f6048a070c1a90029035600a87a300b503462cc8014815f0f5491840a98ba22b7204fcded002901e603c862c80eb1c6403a4093a00e078422d8ded0d2e1c7452780b31d8a027c0b940538bae019201ac0530db21e4401a8dc501921fb4200801d024612dc0b4409180f2343201ec03d059a23c203cc5d10baa01be00a806b005d01960488374808b01e464a8d51008a3eac6ac405180de024c0288065192101be69f8c8d00de)) (q (ReplayFast.packedGroup 4 0x10fc20c801b00d6001c7e0400181c20034356800f009600bc000801300e62452009c00d0d5a3cdc33b8fab00d5003e02886db1f5601ba006c09901d603842a4400b8026003c2058698801300fc75b40078eb212dc00e400581fe149a000c201001a002400c802b1f56000400780630836038c002800701c2002c64040078032000403180e3001e106c0028007084600cc210840901f9002e8e6907f07d200ea003c5db0091001604885af04ea104a000c0070016002410080191f56000420b8a1f07fe1064019801d000a12dc2db8133087e00340158c8107d2001c22d885100763b6405791cd05420c941e6809b0e9e02940794005803208047d58001001200340158c8107d2001c20083fd0036008423c888f017a024c039800511e1008600c800904023eac0008401003600340158c8107d223ec01080371d52033a01dc201016e00f201bc2010a9100860768122800f0064004820101223eac0008419006610041ff802b001a116c01a8057190200741b980071cea1bcc174801b06a2008436b867701c603b42a440218012015c100809100323eac000800d005632041b9840108b600d420c83ff000e39d4019801d0de60ba41a8801b1d1e223c05e8548800f3f0483f86de8003001c00c845b012200d41008037000201c40104037800e) (q (ReplayFast.packedGroup 3 0x8c76589330032002c28080170966107c10e82fd0029000e07080010eae01ac874803f0032009405984b5084200240fd819a80030384007802d000600bc003800d072a00040108a1f00ae23cc16282b9134a26ec00d86770062093c34689e10022129c2b8400d8002022451840078002015c4f94001805e000404a800f001a1b8c0098049000e02440078051087e03a404580cd013d008620b800e803f00d4383400b8802002a00dc00d1e6d005e27f8016803300d40f04013a47e0002008c69f0001003e07088f301d6003c04880b0801f02144f9400d8c5600060068091000200bc901845b01f60404008801f004e) (ReplayFast.packedGroup 2 0x758007001e003401780eb000a002400e80a30002196c0f28003025e007c005400580b603ac00640038eae105c0ed8005000500263ab87550011000600080d4801b038400080d6801703840b0400980021e8a003c0010051000e00180070072087c04f400781c20004072803500f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36050 : (runProg 6 (evenMask 217) (s36050,get4 s36050 0) p36050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h99 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s36050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),Z989,Z989⟩,⟨Z1751,Z6440,Z1751,Z1751⟩,(R u113 (R u99 Z2613 99) 113)⟩,⟨⟨Z180,Z3780,Z180,Z180⟩,⟨Z1146,Z5348,Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z6807,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2781⟩,⟨⟨(R u103 Z345 103),Z4774,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1341,Z5591,Z1341,Z1341⟩,⟨(R u99 Z2230 99),Z7499,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2964⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4938 u12 12) u76 76),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1488 93),Z6064,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7811 u64 64) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),(R (R Z5045 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6556,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,Z2661⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R (R Z5387 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2050,(R Z6859 u104 104),Z2050,Z2050⟩,(R u103 Z2816 103)⟩,⟨⟨(R u80 Z390 80),Z4809,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1363,(R (R Z5735 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2273,(R Z7556 u64 64),Z2273,Z2273⟩,(R Z2996 u124 124)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4960 u12 12) u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1530 93),Z6148,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2492 49),(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z5206,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u99 Z1847 99),(R Z6652 u64 64),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u113 Z2719 113)⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨(R u24 Z1213 24),Z5429,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2152,(R (R Z7015 u64 64) u104 104),Z2152,Z2152⟩,Z2841⟩,⟨⟨(R u78 Z492 78),Z4861,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1402,Z5788,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z7690,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3044⟩,⟨⟨Z922,(R (R Z4979 u12 12) u76 76),Z922,Z922⟩,⟨(R u29 Z1568 29),Z6240,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2526 49),Z3329⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1107 24),Z5318,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6708 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2762⟩,⟨⟨(R Z323 u39 39),(R (R Z4738 u12 12) u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1286 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,Z7165,Z2184,Z2184⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z551,(R (R Z4902 u60 60) u124 124),Z551,Z551⟩,⟨(R (R Z1437 u12 12) u60 60),Z5976,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7741 u104 104),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z959 u17 17),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u80 Z1638 80),(R Z6371 u104 104),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2557 113),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z994 24),(R (R Z5023 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1755,(R Z6504 u104 104),Z1755,Z1755⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨(R Z189 u76 76),Z3795,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1154 24),Z5357,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6817 u64 64),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z2785⟩,⟨⟨Z354,Z4783,Z354,Z354⟩,⟨Z1347,(R (R Z5622 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2238,Z7517,Z2238,Z2238⟩,(R Z2970 u60 60)⟩,⟨⟨Z724,(R (R Z4942 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1493 93),Z6084,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2456 u64 64),Z7823,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,(R (R Z5050 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1829,(R Z6604 u104 104),Z1829,Z1829⟩,Z2670⟩,⟨⟨Z263,Z3843,Z263,Z263⟩,⟨Z1200,(R (R Z5405 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2056,Z6870,Z2056,Z2056⟩,(R u103 Z2821 103)⟩,⟨⟨(R u1 Z420 1),Z4820,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1376,Z5754,Z1376,Z1376⟩,⟨(R (R Z2293 u76 76) u124 124),Z7581,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3011⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4965 u12 12) u76 76),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6164,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨Z1042,Z5213,Z1042,Z1042⟩,⟨(R u99 Z1854 99),Z6668,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2736⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨(R u24 Z1217 24),Z5464,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2165,(R Z7087 u104 104),Z2165,Z2165⟩,(R u24 Z2847 24)⟩,⟨⟨(R u78 Z504 78),Z4872,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1407,(R (R Z5811 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2329,(R Z7706 u104 104),Z2329,Z2329⟩,(R Z3048 u124 124)⟩,⟨⟨Z926,(R (R Z4984 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1582 93),(R Z6264 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2530 49),Z3351⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3739,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1120,Z5327,Z1120,Z1120⟩,⟨Z1937,Z6724,Z1937,Z1937⟩,Z2769⟩,⟨⟨Z328,(R (R Z4742 u12 12) u76 76),Z328,Z328⟩,⟨(R u93 Z1299 93),Z5544,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,Z7285,Z2188,Z2188⟩,(R u49 Z2895 49)⟩,⟨⟨Z557,(R (R Z4923 u12 12) u76 76),Z557,Z557⟩,⟨Z1441,(R Z6000 u104 104),Z1441,Z1441⟩,⟨Z2382,(R Z7753 u64 64),Z2382,Z2382⟩,Z3198⟩,⟨⟨Z968,(R (R Z5003 u12 12) u76 76),Z968,Z968⟩,⟨(R u80 Z1651 80),Z6384,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u49 Z2576 49),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R (R Z5028 u12 12) u76 76),Z998,Z998⟩,⟨(R Z1761 u97 97),Z6520,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2647⟩,⟨⟨(R Z193 u76 76),Z3810,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1167,Z5373,Z1167,Z1167⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6833,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z2792⟩,⟨⟨(R u24 Z363 24),Z4790,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1353,Z5668,Z1353,Z1353⟩,⟨Z2253,(R Z7541 u104 104),Z2253,Z2253⟩,Z2982⟩,⟨⟨(R u80 Z755 80),(R (R Z4950 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),(R Z6100 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7832 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3293⟩⟩,⟨⟨⟨Z61,Z3614,Z61,Z61⟩,⟨Z1024,(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),Z1024,Z1024⟩,⟨Z1833,(R Z6620 u104 104),Z1833,Z1833⟩,Z2677⟩,⟨⟨(R Z273 u14 14),Z3852,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u24 Z1205 24),(R (R Z5415 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2116 109),(R Z6893 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2828⟩,⟨⟨(R u65 Z446 65),Z4825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,Z5770,Z1391,Z1391⟩,⟨(R u45 Z2312 45),(R Z7608 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3021 u60 60)⟩,⟨⟨Z883,(R (R Z4969 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1554 29),Z6192,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2511 113),Z3319⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3689,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,Z6681,Z1864,Z1864⟩,Z2748⟩,⟨⟨(R u78 Z293 78),Z3882,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u24 Z1221 24),Z5477,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2174,(R Z7120 u104 104),Z2174,Z2174⟩,(R u24 Z2856 24)⟩,⟨⟨Z525,Z4885,Z525,Z525⟩,⟨Z1411,Z5849,Z1411,Z1411⟩,⟨(R u45 Z2335 45),(R (R Z7711 u64 64) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z932 u81 81),(R (R Z4989 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1592 93),Z6280,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2549 113),Z3357⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3761,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1138,Z5331,Z1138,Z1138⟩,⟨Z1956,Z6765,Z1956,Z1956⟩,Z2773⟩,⟨⟨(R u103 Z333 103),(R (R Z4747 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1311,Z5552,Z1311,Z1311⟩,⟨Z2205,Z7314,Z2205,Z2205⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z561 u76 76),(R (R Z4928 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6016,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2394 45),(R Z7799 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3206⟩,⟨⟨Z979,(R (R Z5008 u12 12) u76 76),Z979,Z979⟩,⟨Z1731,(R Z6400 u64 64),Z1731,Z1731⟩,(R u49 Z2588 49),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),(R (R Z5040 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z6540 u104 104),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,(R Z2652 u60 60)⟩,⟨⟨(R u1 Z207 1),Z3818,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1191,(R (R Z5379 u60 60) u124 124),Z1191,Z1191⟩,⟨Z2045,Z6841,Z2045,Z2045⟩,(R Z2811 u39 39)⟩,⟨⟨(R u24 Z372 24),Z4802,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1357,(R (R Z5702 u60 60) u124 124),Z1357,Z1357⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7545 u64 64) u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z2992⟩,⟨⟨(R u80 Z759 80),(R (R Z4954 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1507 29),Z6128,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2480 80),Z7846,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5194,Z1031,Z1031⟩,⟨Z1837,Z6636,Z1837,Z1837⟩,(R u49 Z2682 49)⟩,⟨⟨(R u78 Z281 78),Z3857,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u24 Z1209 24),Z5420,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2133 u97 97),(R Z6991 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u103 Z2832 103)⟩,⟨⟨Z459,Z4849,Z459,Z459⟩,⟨Z1395,(R (R Z5783 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z7617 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3038⟩,⟨⟨(R Z906 u17 17),(R (R Z4975 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1564 29),Z6216,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2522,Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),Z5313,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6692,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2754⟩,⟨⟨Z314,(R (R Z4734 u12 12) u76 76),Z314,Z314⟩,⟨(R u24 Z1227 24),(R (R Z5507 u60 60) u124 124),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2179,(R Z7148 u104 104),Z2179,Z2179⟩,Z2871⟩,⟨⟨(R Z535 u12 12),Z4892,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1415,(R (R Z5870 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2358 109),(R Z7722 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z943,(R (R Z4993 u12 12) u76 76),Z943,Z943⟩,⟨Z1604,Z6352,Z1604,Z1604⟩,(R u113 Z2553 113),Z3375⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3765,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1142 u88 88),Z5339,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z6800,Z1969,Z1969⟩,Z2777⟩,⟨⟨(R u103 Z341 103),Z4768,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1322,Z5568,Z1322,Z1322⟩,⟨(R u99 Z2223 99),(R Z7397 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z2942⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z6036,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),(R Z7804 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3211⟩,⟨⟨(R Z984 u81 81),(R (R Z5012 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1736 u33 33),Z6424,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2603 113),Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z990 24),(R (R Z5019 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1752,Z6444,Z1752,Z1752⟩,(R u113 Z2614 113)⟩,⟨⟨Z183,Z3787,Z183,Z183⟩,⟨(R Z1147 u88 88),(R (R Z5349 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,(R Z6810 u104 104),Z1975,Z1975⟩,Z2782⟩,⟨⟨(R u103 Z346 103),Z4778,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1342,(R (R Z5595 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u99 Z2232 99),(R Z7500 u64 64),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z2965⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4939 u12 12) u76 76),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1489 93),(R Z6072 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7818,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1007 24),(R (R Z5046 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6560,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,Z2664⟩,⟨⟨(R u65 Z239 65),Z3824,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),Z5388,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2053 u39 39),(R (R Z6862 u64 64) u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2817⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4810 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1368,Z5739,Z1368,Z1368⟩,⟨Z2279,Z7559,Z2279,Z2279⟩,Z2997⟩,⟨⟨(R u80 Z812 80),(R (R Z4962 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1531 93),Z6152,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2495 49),(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,Z5207,Z1039,Z1039⟩,⟨(R u99 Z1848 99),Z6656,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u113 Z2720 113)⟩,⟨⟨Z286,Z3874,Z286,Z286⟩,⟨(R u24 Z1214 24),Z5434,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2156,Z7017,Z2156,Z2156⟩,Z2843⟩,⟨⟨Z495,Z4864,Z495,Z495⟩,⟨Z1403,Z5798,Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z7691,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3045⟩,⟨⟨Z923,(R (R Z4980 u12 12) u76 76),Z923,Z923⟩,⟨(R u29 Z1569 29),Z6244,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2527 49),Z3331⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3732,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1108 24),Z5320,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6712 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2763⟩,⟨⟨(R Z324 u39 39),(R (R Z4739 u12 12) u76 76),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1287 93),Z5538,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,(R Z7207 u104 104),Z2185,Z2185⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z554,Z4903,Z554,Z554⟩,⟨(R (R Z1438 u12 12) u60 60),Z5980,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2363 109),(R Z7742 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3195⟩,⟨⟨(R Z960 u17 17),(R (R Z5000 u12 12) u76 76),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u80 Z1642 80),(R Z6372 u104 104),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2558 113),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z995 24),(R (R Z5025 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1756,Z6508,Z1756,Z1756⟩,Z2628⟩,⟨⟨Z190,Z3797,Z190,Z190⟩,⟨(R u24 Z1155 24),(R (R Z5360 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2019 103),Z6829,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2786⟩,⟨⟨(R u24 Z356 24),Z4784,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1348,(R (R Z5635 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2242,(R Z7523 u104 104),Z2242,Z2242⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z746 u16 16),(R (R Z4946 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),Z6088,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7825,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),Z1018,Z1018⟩,⟨Z1830,(R Z6608 u104 104),Z1830,Z1830⟩,Z2673⟩,⟨⟨(R Z269 u14 14),Z3847,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 Z1202 24),Z5406,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),(R Z6873 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2822⟩,⟨⟨(R u65 Z434 65),Z4822,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5757,Z1380,Z1380⟩,⟨(R (R Z2294 u76 76) u124 124),Z7582,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3016⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4966 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1535 93),(R Z6168 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2506 113),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R Z6672 u64 64),Z1858,Z1858⟩,Z2742⟩,⟨⟨(R u78 Z290 78),Z3879,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u24 Z1218 24),Z5466,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2170,(R Z7099 u104 104),Z2170,Z2170⟩,(R u24 Z2850 24)⟩,⟨⟨Z505,(R (R Z4873 u60 60) u124 124),Z505,Z505⟩,⟨Z1408,Z5812,Z1408,Z1408⟩,⟨(R u45 Z2330 45),(R Z7707 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3049 u124 124)⟩,⟨⟨Z927,(R (R Z4985 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1583 93),Z6268,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2531 49),Z3352⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1127,Z5328,Z1127,Z1127⟩,⟨Z1940,(R Z6730 u64 64),Z1940,Z1940⟩,Z2770⟩,⟨⟨Z329,(R (R Z4744 u12 12) u76 76),Z329,Z329⟩,⟨(R Z1304 u81 81),Z5547,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2189,(R Z7291 u64 64),Z2189,Z2189⟩,(R u49 Z2902 49)⟩,⟨⟨Z558,(R (R Z4924 u12 12) u76 76),Z558,Z558⟩,⟨Z1444,Z6004,Z1444,Z1444⟩,⟨(R u45 Z2383 45),Z7761,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3199⟩,⟨⟨Z969,(R (R Z5005 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1654 u88 88),Z6388,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2577 49),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R (R Z5036 u12 12) u76 76),Z999,Z999⟩,⟨(R Z1762 u97 97),Z6524,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2649 u60 60)⟩,⟨⟨Z194,Z3811,Z194,Z194⟩,⟨Z1186,Z5375,Z1186,Z1186⟩,⟨(R (R u103 Z2027 103) u104 104),Z6834,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2796⟩,⟨⟨(R u24 Z365 24),Z4795,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1354,(R (R Z5669 u60 60) u124 124),Z1354,Z1354⟩,⟨(R Z2263 u60 60),(R Z7542 u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z2989⟩,⟨⟨(R u80 Z756 80),(R (R Z4951 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1502 29),Z6108,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2468 80),Z7833,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),Z1025,Z1025⟩,⟨Z1834,(R Z6624 u104 104),Z1834,Z1834⟩,(R Z2678 u124 124)⟩,⟨⟨(R u78 Z275 78),Z3854,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u24 Z1206 24),(R (R Z5416 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2121 109),(R Z6900 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u65 Z447 65),Z4828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5771 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u109 Z2313 109),(R (R Z7611 u64 64) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3022 u60 60)⟩,⟨⟨Z900,(R (R Z4970 u12 12) u76 76),Z900,Z900⟩,⟨(R u29 Z1555 29),Z6196,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2512 113),Z3320⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),Z6683,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2749⟩,⟨⟨Z296,Z3883,Z296,Z296⟩,⟨(R u24 Z1222 24),(R (R Z5478 u60 60) u124 124),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2176,Z7121,Z2176,Z2176⟩,(R u24 Z2859 24)⟩,⟨⟨Z530,(R (R Z4886 u60 60) u124 124),Z530,Z530⟩,⟨Z1412,(R (R Z5850 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2337 45),Z7712,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z933 u81 81),(R (R Z4990 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1593 93),Z6284,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2550 113),Z3359⟩⟩,⟨⟨⟨Z164,Z3762,Z164,Z164⟩,⟨Z1139,Z5334,Z1139,Z1139⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,Z2774⟩,⟨⟨(R u103 Z335 103),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1316,Z5555,Z1316,Z1316⟩,⟨Z2212,(R Z7370 u104 104),Z2212,Z2212⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z562 u76 76),(R (R Z4930 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6020,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2395 45),(R Z7801 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3207⟩,⟨⟨Z980,(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),Z980,Z980⟩,⟨(R Z1733 u33 33),Z6408,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u49 Z2590 49),Z3462⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3551,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1003,(R (R Z5041 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6544,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R Z2653 u60 60)⟩,⟨⟨(R u65 Z221 65),Z3820,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z5381,Z1192,Z1192⟩,⟨Z2046,Z6842,Z2046,Z2046⟩,(R Z2812 u39 39)⟩,⟨⟨Z380,Z4803,Z380,Z380⟩,⟨Z1358,Z5713,Z1358,Z1358⟩,⟨(R (R Z2268 u12 12) u60 60),Z7546,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z776 u77 77),(R (R Z4955 u12 12) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1509 29),Z6132,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2482 u104 104),(R Z7848 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,Z5197,Z1035,Z1035⟩,⟨Z1838,Z6640,Z1838,Z1838⟩,(R u113 Z2708 113)⟩,⟨⟨(R u78 Z282 78),Z3861,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u24 Z1210 24),Z5421,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2136,Z6994,Z2136,Z2136⟩,(R u103 Z2833 103)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4855,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1396,Z5784,Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R Z7622 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3041⟩,⟨⟨(R Z907 u17 17),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1565 29),Z6220,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2523 49),Z3326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1091 u81 81),Z5314,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6696,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2755⟩,⟨⟨Z317,(R (R Z4735 u12 12) u76 76),Z317,Z317⟩,⟨(R u29 Z1255 29),Z5521,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,(R (R Z7151 u64 64) u104 104),Z2180,Z2180⟩,Z2877⟩,⟨⟨(R Z536 u12 12),(R (R Z4895 u60 60) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1418,Z5956,Z1418,Z1418⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7725,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z953,(R (R Z4995 u12 12) u76 76),Z953,Z953⟩,⟨Z1606,Z6360,Z1606,Z1606⟩,(R u113 Z2554 113),Z3380⟩⟩,⟨⟨⟨Z173,Z3767,Z173,Z173⟩,⟨(R Z1143 u88 88),Z5340,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1971 u104 104),Z6801,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2778⟩,⟨⟨(R u103 Z342 103),Z4769,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1323,(R (R Z5574 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u99 Z2224 99),(R Z7493 u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z2946⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4935 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1484 93),Z6048,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7807 u64 64) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z985 u81 81),(R (R Z5015 u12 12) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1737 u33 33),Z6428,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 (R u99 Z2604 99) 113),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z992,(R (R Z5020 u12 12) u76 76),Z992,Z992⟩,⟨Z1753,(R Z6448 u64 64),Z1753,Z1753⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨Z186,Z3793,Z186,Z186⟩,⟨Z1148,Z5350,Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z6811,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2783⟩,⟨⟨Z347,(R (R Z4781 u60 60) u124 124),Z347,Z347⟩,⟨Z1343,(R (R Z5614 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u99 Z2233 99),(R Z7514 u104 104),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R Z2967 u60 60)⟩,⟨⟨(R u78 Z714 78),(R (R Z4940 u12 12) u76 76),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1490 93),Z6076,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),Z7819,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),(R (R Z5047 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6564,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2666⟩,⟨⟨(R Z244 u77 77),Z3825,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1198 u88 88),(R (R Z5400 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2054 u39 39),Z6863,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u103 Z2819 103)⟩,⟨⟨Z406,Z4814,Z406,Z406⟩,⟨Z1369,(R (R Z5740 u60 60) u124 124),Z1369,Z1369⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7566 u64 64),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u80 Z813 80),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6156,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u49 Z2496 49),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),Z5208,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u99 Z1852 99),Z6660,(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2731⟩,⟨⟨(R u78 Z287 78),Z3875,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u24 Z1215 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2158,(R Z7021 u64 64),Z2158,Z2158⟩,(R u24 Z2844 24)⟩,⟨⟨(R u78 Z502 78),(R (R Z4865 u60 60) u124 124),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1404,(R (R Z5799 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2325 109),(R Z7696 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3046 u124 124)⟩,⟨⟨Z924,(R (R Z4981 u12 12) u76 76),Z924,Z924⟩,⟨(R u93 Z1580 93),Z6252,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2528 49),Z3339⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),Z5323,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,Z2764⟩,⟨⟨(R Z325 u39 39),(R (R Z4740 u12 12) u76 76),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1292 93),Z5541,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,(R (R Z7271 u64 64) u104 104),Z2186,Z2186⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z555,(R (R Z4921 u12 12) u76 76),Z555,Z555⟩,⟨(R (R Z1439 u12 12) u60 60),Z5988,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7748,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3196⟩,⟨⟨(R Z962 u17 17),(R (R Z5001 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u80 Z1644 80),Z6376,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2574,Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3506,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z996 24),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1759 u97 97),Z6512,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2640⟩,⟨⟨(R Z191 u76 76),Z3799,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1158 24),Z5361,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z6831 u104 104),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,Z2787⟩,⟨⟨(R u24 Z359 24),Z4788,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1349,(R (R Z5660 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2243,(R Z7539 u104 104),Z2243,Z2243⟩,Z2978⟩,⟨⟨(R Z747 u16 16),(R (R Z4948 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1497 93),Z6092,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7829 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R (R Z5052 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1831,(R Z6612 u104 104),Z1831,Z1831⟩,(R Z2675 u124 124)⟩,⟨⟨Z270,Z3848,Z270,Z270⟩,⟨(R u24 Z1203 24),(R (R Z5409 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),Z6876,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u65 Z440 65),(R (R Z4823 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R (R Z5758 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R Z7605 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3018⟩,⟨⟨(R u80 Z823 80),(R (R Z4967 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6180,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u113 Z2507 113),Z3317⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1065 u17 17),Z5224,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1859,Z6676,Z1859,Z1859⟩,Z2743⟩,⟨⟨(R u78 Z291 78),Z3880,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u24 Z1219 24),Z5469,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2171,Z7100,Z2171,Z2171⟩,Z2852⟩,⟨⟨(R Z509 u76 76),Z4874,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1409,(R (R Z5847 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z7708 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3050 u124 124)⟩,⟨⟨Z928,(R (R Z4987 u12 12) u76 76),Z928,Z928⟩,⟨(R u93 Z1590 93),Z6272,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2532 49),Z3353⟩⟩,⟨⟨⟨Z147,Z3758,Z147,Z147⟩,⟨Z1128,Z5329,Z1128,Z1128⟩,⟨Z1943,(R Z6740 u104 104),Z1943,Z1943⟩,Z2771⟩,⟨⟨(R u103 Z330 103),(R (R Z4745 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1307,(R (R Z5548 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2193,Z7307,Z2193,Z2193⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z559 u76 76),(R (R Z4925 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1450,Z6008,Z1450,Z1450⟩,⟨(R u45 Z2385 45),(R Z7797 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3202⟩,⟨⟨Z970,(R (R Z5006 u12 12) u76 76),Z970,Z970⟩,⟨Z1712,Z6392,Z1712,Z1712⟩,(R u49 Z2579 49),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1000 24),(R (R Z5038 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1763 u97 97),Z6528,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2650 u60 60)⟩,⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,Z5376,Z1187,Z1187⟩,⟨Z2041,(R Z6838 u64 64),Z2041,Z2041⟩,(R Z2808 u39 39)⟩,⟨⟨Z366,(R (R Z4796 u60 60) u124 124),Z366,Z366⟩,⟨Z1355,Z5670,Z1355,Z1355⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z7543 u104 104),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z2990⟩,⟨⟨(R u80 Z757 80),(R (R Z4952 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1504 29),Z6116,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,Z7835,Z2473,Z2473⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R (R Z5056 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1835,(R (R Z6628 u64 64) u104 104),Z1835,Z1835⟩,(R Z2679 u124 124)⟩,⟨⟨Z276,Z3855,Z276,Z276⟩,⟨(R u24 Z1207 24),Z5417,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2122 109),(R Z6951 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u65 Z452 65),(R (R Z4835 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5776 u60 60) u124 124),Z1393,Z1393⟩,⟨(R u109 Z2314 109),Z7612,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z903,(R (R Z4972 u12 12) u76 76),Z903,Z903⟩,⟨(R u29 Z1556 29),(R Z6204 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2515 113),Z3321⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3692,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z5275,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),Z6684,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2750⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R u24 Z1224 24),Z5492,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2177,(R Z7145 u104 104),Z2177,Z2177⟩,Z2867⟩,⟨⟨Z531,Z4887,Z531,Z531⟩,⟨Z1413,Z5852,Z1413,Z1413⟩,⟨(R u109 Z2356 109),Z7714,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z934 u81 81),(R (R Z4991 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1594 93),Z6288,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2551 113),Z3372⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1140,Z5336,Z1140,Z1140⟩,⟨Z1967,(R Z6798 u104 104),Z1967,Z1967⟩,Z2775⟩,⟨⟨(R u103 Z336 103),(R (R Z4749 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1317,(R (R Z5556 u60 60) u124 124),Z1317,Z1317⟩,⟨(R u99 Z2217 99),(R Z7382 u64 64),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z563 u76 76),(R (R Z4931 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6024,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2398 45),(R (R Z7802 u64 64) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3208⟩,⟨⟨Z981,(R (R Z5010 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1734 u33 33),Z6412,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R Z2600 u35 35),Z3465⟩⟩⟩,⟨⟨⟨⟨Z35,Z3555,Z35,Z35⟩,⟨Z1004,(R (R Z5043 u12 12) u76 76),Z1004,Z1004⟩,⟨(R u99 Z1799 99),Z6548,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R Z2654 u60 60)⟩,⟨⟨(R u65 Z226 65),Z3821,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,Z5383,Z1193,Z1193⟩,⟨Z2047,(R Z6856 u104 104),Z2047,Z2047⟩,(R Z2813 u39 39)⟩,⟨⟨(R u80 Z381 80),Z4804,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1359,(R (R Z5714 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2269,(R Z7551 u64 64),Z2269,Z2269⟩,(R Z2994 u124 124)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4956 u12 12) u76 76),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u93 Z1527 93),(R Z6140 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2490 49),Z3305⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z5199,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1839 u35 35),Z6644,(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u113 Z2713 113)⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨(R u24 Z1211 24),Z5427,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2150,(R Z7009 u104 104),Z2150,Z2150⟩,Z2835⟩,⟨⟨(R Z483 u12 12),(R (R Z4856 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1400,(R (R Z5786 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z7625,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3042⟩,⟨⟨Z920,(R (R Z4977 u12 12) u76 76),Z920,Z920⟩,⟨(R u29 Z1566 29),Z6224,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2524 49),Z3327⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3726,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1095,Z5316,Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R Z6700 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2756⟩,⟨⟨Z321,(R (R Z4736 u12 12) u76 76),Z321,Z321⟩,⟨(R Z1278 u17 17),Z5522,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2182,Z7154,Z2182,Z2182⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z537 u12 12),(R (R Z4898 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1424,Z5960,Z1424,Z1424⟩,⟨(R u109 Z2360 109),(R Z7729 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z957 u17 17),(R (R Z4996 u12 12) u76 76),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u24 Z1611 24),Z6364,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u113 Z2555 113),Z3382⟩⟩,⟨⟨⟨Z174,Z3769,Z174,Z174⟩,⟨(R Z1144 u88 88),Z5342,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1972 u104 104),Z6804,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2779⟩,⟨⟨Z343,Z4770,Z343,Z343⟩,⟨Z1327,(R (R Z5581 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2225,Z7494,Z2225,Z2225⟩,Z2952⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4936 u12 12) u76 76),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1485 93),Z6052,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R Z7808 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z986 u81 81),(R (R Z5016 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1749,Z6432,Z1749,Z1749⟩,(R u113 Z2605 113),Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z993,(R (R Z5022 u12 12) u76 76),Z993,Z993⟩,⟨Z1754,Z6496,Z1754,Z1754⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z188 u76 76),Z3794,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1151 24),Z5353,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6812,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z2784⟩,⟨⟨Z353,Z4782,Z353,Z353⟩,⟨Z1344,Z5621,Z1344,Z1344⟩,⟨(R u99 Z2235 99),Z7516,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R Z2969 u60 60)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4941 u12 12) u76 76),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1492 93),Z6080,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R Z7822 u64 64),Z2435,Z2435⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3586,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),Z1009,Z1009⟩,⟨Z1818,(R Z6568 u64 64),Z1818,Z1818⟩,Z2667⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R Z1199 u88 88),Z5401,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2055 u39 39),(R Z6868 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2820⟩,⟨⟨(R u1 Z408 1),Z4815,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5747 u60 60) u124 124),Z1370,Z1370⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z7580 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z2999⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4964 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u93 Z1533 93),Z6160,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2499 49),Z3314⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨(R Z1041 u88 88),Z5211,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1853 99),Z6664,(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2734⟩,⟨⟨(R u78 Z288 78),Z3877,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u24 Z1216 24),(R (R Z5451 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2164,Z7029,Z2164,Z2164⟩,Z2846⟩,⟨⟨(R u78 Z503 78),Z4867,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1406,Z5800,Z1406,Z1406⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7705 u104 104),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R Z3047 u124 124)⟩,⟨⟨Z925,(R (R Z4982 u12 12) u76 76),Z925,Z925⟩,⟨(R u93 Z1581 93),Z6256,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2529 49),Z3341⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3735,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1114,(R (R Z5324 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1936,(R Z6723 u104 104),Z1936,Z1936⟩,Z2768⟩,⟨⟨(R Z326 u39 39),(R (R Z4741 u12 12) u76 76),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1293 93),Z5542,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R Z7277 u64 64),Z2187,Z2187⟩,Z2893⟩,⟨⟨Z556,(R (R Z4922 u12 12) u76 76),Z556,Z556⟩,⟨Z1440,Z5992,Z1440,Z1440⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7749,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3197⟩,⟨⟨Z967,(R (R Z5002 u12 12) u76 76),Z967,Z967⟩,⟨(R u80 Z1648 80),Z6380,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2575,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,(R (R Z5027 u12 12) u76 76),Z997,Z997⟩,⟨(R Z1760 u97 97),Z6516,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2644⟩,⟨⟨(R Z192 u76 76),Z3800,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1160,Z5369,Z1160,Z1160⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6832,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z2789⟩,⟨⟨Z360,Z4789,Z360,Z360⟩,⟨Z1350,Z5666,Z1350,Z1350⟩,⟨Z2247,(R Z7540 u104 104),Z2247,Z2247⟩,Z2979⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6096,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7831 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5053 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1832,(R Z6616 u104 104),Z1832,Z1832⟩,(R Z2676 u124 124)⟩,⟨⟨(R Z271 u14 14),Z3850,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u24 Z1204 24),(R (R Z5412 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2115 109),(R Z6883 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u65 Z441 65),Z4824,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,Z5760,Z1388,Z1388⟩,⟨(R u45 Z2303 45),(R Z7606 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4968 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1553,Z6184,Z1553,Z1553⟩,(R u113 Z2508 113),Z3318⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z5233,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z6680,Z1860,Z1860⟩,Z2745⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u24 Z1220 24),(R (R Z5470 u60 60) u124 124),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2173,(R Z7106 u64 64),Z2173,Z2173⟩,(R u24 Z2853 24)⟩,⟨⟨Z512,Z4875,Z512,Z512⟩,⟨Z1410,Z5848,Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R Z7709 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3051⟩,⟨⟨(R Z930 u81 81),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1591 93),Z6276,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2548,Z3355⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3759,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1131,Z5330,Z1131,Z1131⟩,⟨Z1948,(R Z6747 u64 64),Z1948,Z1948⟩,Z2772⟩,⟨⟨Z332,(R (R Z4746 u12 12) u76 76),Z332,Z332⟩,⟨Z1309,Z5549,Z1309,Z1309⟩,⟨Z2199,(R Z7312 u104 104),Z2199,Z2199⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z560 u76 76),(R (R Z4926 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6012,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2386 45),(R Z7798 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3205⟩,⟨⟨Z971,(R (R Z5007 u12 12) u76 76),Z971,Z971⟩,⟨Z1723,Z6396,Z1723,Z1723⟩,(R u49 Z2586 49),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1001 24),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z6532 u64 64),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,Z2651⟩,⟨⟨(R u1 Z206 1),Z3816,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1190,Z5378,Z1190,Z1190⟩,⟨Z2044,(R Z6840 u104 104),Z2044,Z2044⟩,(R Z2810 u39 39)⟩,⟨⟨(R u24 Z369 24),Z4799,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1356,(R (R Z5695 u60 60) u124 124),Z1356,Z1356⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7544 u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z2991⟩,⟨⟨(R u80 Z758 80),(R (R Z4953 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),Z6120,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2474 80),Z7844,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,Z5193,Z1030,Z1030⟩,⟨Z1836,Z6632,Z1836,Z1836⟩,(R Z2680 u124 124)⟩,⟨⟨Z277,Z3856,Z277,Z277⟩,⟨(R u24 Z1208 24),Z5419,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2128 109),Z6985,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2831⟩,⟨⟨(R Z455 u77 77),Z4847,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1394,Z5777,Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z7614,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3037⟩,⟨⟨(R Z904 u17 17),(R (R Z4973 u12 12) u76 76),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1557 29),Z6212,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3324⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z5302,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1880 45),(R Z6688 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2752⟩,⟨⟨Z308,Z3886,Z308,Z308⟩,⟨(R u24 Z1226 24),(R (R Z5503 u60 60) u124 124),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2178,(R Z7146 u104 104),Z2178,Z2178⟩,Z2868⟩,⟨⟨(R Z533 u12 12),(R (R Z4891 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1414,(R (R Z5863 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2357 109),(R Z7717 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z936,(R (R Z4992 u12 12) u76 76),Z936,Z936⟩,⟨(R u93 Z1595 93),(R Z6292 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2552 113),Z3373⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3764,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1141,(R (R Z5337 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1968,Z6799,Z1968,Z1968⟩,Z2776⟩,⟨⟨Z340,(R (R Z4750 u12 12) u76 76),Z340,Z340⟩,⟨Z1321,Z5557,Z1321,Z1321⟩,⟨(R u99 Z2220 99),Z7390,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u113 Z2939 113)⟩,⟨⟨Z564,(R (R Z4933 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1468 29),(R Z6028 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7803 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3209⟩,⟨⟨(R Z983 u81 81),(R (R Z5011 u12 12) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1735 u33 33),(R Z6420 u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2602 113),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),Z1005,Z1005⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6552,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,Z2660⟩,⟨⟨(R u65 Z232 65),Z3822,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),Z5386,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,(R Z6857 u104 104),Z2048,Z2048⟩,Z2815⟩,⟨⟨(R u80 Z384 80),Z4806,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1360,Z5732,Z1360,Z1360⟩,⟨Z2270,Z7552,Z2270,Z2270⟩,(R Z2995 u124 124)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4957 u12 12) u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1528 93),Z6144,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2491 49),Z3310⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R (R Z5205 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u99 Z1846 99),Z6648,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u78 Z284 78),Z3868,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u24 Z1212 24),(R (R Z5428 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2151,(R Z7010 u104 104),Z2151,Z2151⟩,Z2840⟩,⟨⟨(R u78 Z491 78),Z4859,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1401,(R (R Z5787 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2320 109),(R Z7689 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3043⟩,⟨⟨Z921,(R (R Z4978 u12 12) u76 76),Z921,Z921⟩,⟨(R u29 Z1567 29),(R Z6232 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2525 49),Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3729,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1106 24),Z5317,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z1906 109),Z6704,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2757⟩,⟨⟨(R Z322 u39 39),(R (R Z4737 u12 12) u76 76),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1281 93),Z5523,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,(R Z7157 u64 64),Z2183,Z2183⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z550,Z4899,Z550,Z550⟩,⟨(R Z1435 u60 60),Z5968,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2361 109),(R Z7732 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z958 u17 17),(R (R Z4998 u12 12) u76 76),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6369 u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2556 113),Z3384⟩⟩,⟨⟨⟨Z177,Z3774,Z177,Z177⟩,⟨(R Z1145 u88 88),Z5345,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6805 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2780⟩,⟨⟨(R u103 Z344 103),Z4772,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1335,(R (R Z5585 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u99 Z2229 99),Z7495,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2953⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4937 u12 12) u76 76),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1486 93),Z6060,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R Z7810 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3242⟩,⟨⟨(R Z988 u81 81),(R (R Z5017 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1750,Z6436,Z1750,Z1750⟩,(R u113 Z2612 113),Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36050 ok36050)
