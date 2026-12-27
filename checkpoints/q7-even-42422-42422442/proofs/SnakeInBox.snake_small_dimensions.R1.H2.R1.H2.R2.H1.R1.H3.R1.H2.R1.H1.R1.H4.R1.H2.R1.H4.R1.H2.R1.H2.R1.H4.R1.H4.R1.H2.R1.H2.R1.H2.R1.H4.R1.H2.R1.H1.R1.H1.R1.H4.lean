import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (node (lf 6715326495144419672198) (lf 109960827043856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 1071941932593037320) (lf 499755) (lf 499755)) (node (lf 942187) (lf 107763145932836) (lf 942187) (lf 942187))) (node (node (lf 11208417415) (lf 900827137522073616) (lf 11208417415) (lf 11208417415)) (node (lf 55528894341157) (lf 7379409283991684235292) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922736) (lf 13154607172) (lf 140750441922736) (lf 140750441922736)) (node (lf 1621353597059760200) (lf 7305658340891777351716) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11611119757) (lf 98967322124340) (lf 11611119757) (lf 11611119757)) (node (lf 26941055082509) (lf 109961766567966) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 9076428662987640897544) (lf 128106595131529) (lf 128106595131529)) (lf 16577781943)) (node (node (lf 12013707411) (lf 1008922877850550356) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 7822284274044454305838) (lf 1466419) (lf 1466419)) (node (lf 7986667543) (lf 107761669537806) (lf 7986667543) (lf 7986667543)) (lf 3522845))) (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 84122774184073) (lf 7084261376612771282968) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 1062934733606715404) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 135251071254566) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499207) (lf 819744752580083736) (lf 110510650499207) (lf 110510650499207)) (node (lf 1368103) (lf 8264916049926136627228) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 1044925283906158628) (lf 15369576645) (lf 15369576645)) (node (lf 200118431989804) (lf 9445525690541763067942) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 9731956875) (lf 11544059948) (lf 9731956875) (lf 9731956875)) (node (lf 8707709976289488486564) (lf 954863187835650102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988999) (lf 9445471630853560107016) (lf 14966988999) (lf 14966988999)) (lf 17181868220)) (node (node (lf 99516339626131) (lf 6420151563962208682000) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412517) (lf 105565196386356) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510272537) (lf 82473304375316) (lf 6510272537) (lf 6510272537)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3228021) (lf 4630618117) (lf 4630618117)) (node (lf 10478020865789331144716) (lf 8264916047727113371672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548445) (lf 1071941932995690510) (lf 1548445) (lf 1548445)) (node (lf 15906676933) (lf 17180917816) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 734173611149213724) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 7379562406379015110684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 882802294390292528) (lf 15503777927) (lf 15503777927)) (node (lf 7852679219) (lf 9003056050843736145988) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854093) (lf 954862087988478004) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015240155279) (lf 15033761888) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513262256791027728) (lf 9445372553860781031436) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3219847)) (node (node (lf 7822230218758660702340) (lf 6420178585559972954128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 116560447045686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 9002749779680795328532) (lf 6510321749) (lf 6510321749)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 855771350710796430) (lf 7896026202248525037592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 792718756635082774) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 130855843250256) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887580933094851559428) (lf 819741998096760862) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1044931881915941000) (lf 11275583518) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535120437257) (lf 1098986071620747332) (lf 44535120437257) (lf 44535120437257)) (lf 2007269)) (node (node (lf 97316510998665) (lf 954868679756505152) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524526761) (lf 8265006130714777223212) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704818709) (lf 738667308461096972) (lf 5704818709) (lf 5704818709)) (lf 3195149)) (node (node (lf 87421443301523) (lf 7822203192758487072784) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 8265105231896812109908) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338129) (lf 7231862349700968775702) (lf 6510338129) (lf 6510338129)) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3293529) (lf 155655) (lf 155655)) (node (lf 7896026205551489900678) (lf 5829873772398985314328) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11584834534455200006170) (lf 698136016963354636) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925349) (lf 130852890460196) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (node (lf 10773348927598900822020) (lf 86871887822876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 15838961772) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 882795691481956388) (lf 15638257833) (lf 15638257833))) (node (node (lf 25839664226315) (lf 123156577935456) (lf 25839664226315) (lf 25839664226315)) (node (lf 59926403915789) (lf 117658348077086) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 81372987424776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577896681)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 7717937171) (lf 7822320302841473335342) (lf 7717937171) (lf 7717937171)) (node (lf 135804653068487) (lf 130851414065166) (lf 135804653068487) (lf 135804653068487)) (lf 3473695))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 84122707067016) (lf 8264852997332330070040) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074925) (lf 698139315632504846) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 108863462883376) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 900809545872900120) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811120685952352403462) (lf 7895990175650529263644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1153011674963247140) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 882802288551723056) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671497359) (lf 900815593925050414) (lf 10671497359) (lf 10671497359)) (node (lf 8707709976289488437388) (lf 963875884648546368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845511) (lf 1152996279987929096) (lf 16040845511) (lf 16040845511)) (lf 1720445434319323198)) (node (node (lf 99516339658901) (lf 7822104113566684741648) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 7896161325630509187124) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704851481) (lf 96766955749396) (lf 5704851481) (lf 5704851481)) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 86321998758028) (lf 7822203197156533583896) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592287) (lf 738675560972320788) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 130855037943876) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 819744752848519196) (lf 1138699) (lf 1138699)) (node (lf 97318121824393) (lf 105563585773596) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 1062946279485440048) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443662515) (lf 9445804936808404729936) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398543) (lf 12080144436) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010555477762724118670) (lf 95669054717996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206729) (lf 6051207673089068548108) (lf 15101206729) (lf 15101206729)) (lf 3293443)) (node (node (lf 17044108140563) (lf 86871082516496) (lf 17044108140563) (lf 17044108140563)) (node (lf 34638441930791) (lf 7822320312737077985344) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510338135) (lf 9445669795834234535956) (lf 6510338135) (lf 6510338135)) (lf 3326265))) (node (node (node (lf 2617368583) (lf 98966985793588) (lf 2617368583) (lf 2617368583)) (node (lf 8191210140077751713934) (lf 7822284261949826400280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862534705) (lf 936833944711200790) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638257831) (lf 135255500439656) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731940491) (lf 900806791725080606) (lf 9731940491) (lf 9731940491)) (node (lf 7181017131) (lf 94568603549726) (lf 7181017131) (lf 7181017131)) (node (lf 7047094345) (lf 1044943975603830854) (lf 7047094345) (lf 7047094345)) (lf 16443416757)) (node (node (lf 792713258540826760) (lf 1008913531800387648) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524493969) (lf 7896161321232462676012) (lf 97318524493969) (lf 97318524493969)) (node (lf 134704470319301) (lf 9445480640251838119948) (lf 134704470319301) (lf 134704470319301)) (lf 3244303)) (node (node (lf 100615985504407) (lf 7379508356586416799760) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107986125593821334) (lf 698134917183275016) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345490641) (lf 9076536757075279380502) (lf 141302345490641) (lf 141302345490641)) (lf 3260741)))) (node (node (node (node (lf 548883) (lf 3539291) (lf 548883) (lf 548883)) (node (lf 1677910037) (lf 6641530511643681980440) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 738675560435449868) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 96768163708966) (lf 1892547) (lf 1892547))) (node (node (lf 9739988966106397196292) (lf 878287699444989976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692598437) (lf 11275567132) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 16509747227) (lf 1728707) (lf 1728707)) (node (lf 1049465172316979368) (lf 1107975676205924388) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 25840603750411) (lf 25840603750411)) (node (lf 90673421238059478307651596) (lf 11544100908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906513093) (lf 96766150443016) (lf 15906513093) (lf 15906513093)) (lf 16510779624)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 8265096203806836424750) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 6125057700878335901710) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 237595) (lf 963862689435271192) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 747682759824424974) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 135251742343216) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 954870333587488792) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875314855) (lf 7896017197248293535772) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 891803996086911014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 9445615768031868780592) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 11745222795) (lf 11745222795)) (node (lf 61026184060943) (lf 963880282695057480) (lf 61026184060943) (lf 61026184060943)) (node (lf 122059750949006) (lf 7674737322161552801800) (lf 122059750949006) (lf 122059750949006)) (lf 8657838145)) (node (node (lf 117110136316053) (lf 6346382602065745772560) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549291054011318296) (lf 127553281785876) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 882790749048438804) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 114362497499206) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 1008895937198424092) (lf 9597722763) (lf 9597722763)) (node (lf 128104984289445) (lf 7896161312436369653788) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436416071) (lf 108862053597240) (lf 5436416071) (lf 5436416071)) (lf 2007157)) (node (node (lf 44533509398537) (lf 1008906383028650038) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715618958) (lf 98967589650476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 96766418878476) (lf 14430150867) (lf 14430150867)) (lf 3547567)) (node (node (lf 47832447000599) (lf 963862688898400272) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 8265096213702441074752) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376054815) (lf 96767089967126) (lf 6376054815) (lf 6376054815)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 107213659176976) (lf 4765048839) (lf 4765048839)) (node (lf 352291) (lf 7822320290746845429784) (lf 352291) (lf 352291)) (node (lf 11806492703664705601584) (lf 1153006726825377814) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16577781959) (lf 134156391448686) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743109) (lf 963857187447791646) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452171) (lf 8264952079822667284510) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 1098992668690514000) (lf 114912455614661) (lf 114912455614661)) (lf 2023543)) (node (node (lf 936845489248256136) (lf 954873077803057219) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751766673) (lf 7822230230848925761582) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112082825364) (lf 9445795892225754628108) (lf 117112082825364) (lf 117112082825364)) (lf 3162391)) (node (node (lf 118209782161559) (lf 7822239221555506102288) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 10402988040) (lf 31339772813337) (lf 31339772813337)) (node (lf 140752589668560) (lf 9445525681745670045718) (lf 140752589668560) (lf 140752589668560)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 31337759285257) (lf 7822122132363240767512) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 882790748511567884) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 114360350015526) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143287027277830) (lf 774708756306296856) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8412526040113757855906) (lf 7084324429206577840156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940559313576148996) (lf 792723704772952100) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 8560181053094384680996) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448974183116652550) (lf 864785697394393132) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304007577765) (lf 900818892795478068) (lf 130304007577765) (lf 130304007577765)) (node (lf 15839396036) (lf 114358336749576) (lf 15839396036) (lf 15839396036)) (lf 17248919741)) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 123156980039726) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 9076536752677232869390) (lf 6510272597) (lf 6510272597)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 1302683) (lf 6641602569237720039448) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 891797947900542990) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 13959299128) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261177481) (lf 1008913529116033048) (lf 110512261177481) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 7822239228152575868956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512007) (lf 1098969578946330662) (lf 13490512007) (lf 13490512007)) (node (lf 16040943791) (lf 1153029265336860728) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 13087653934) (lf 11745353871) (lf 11745353871)) (node (lf 91276186993368266130636814) (lf 1008922876038611028) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 9445669789237164769288) (lf 1712209) (lf 1712209)) (lf 17248821441)) (node (node (lf 117110136283269) (lf 7379400270195359711248) (lf 117110136283269) (lf 117110136283269)) (node (lf 846776247694688404) (lf 105565330604086) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827027) (lf 140747421515796) (lf 1827027) (lf 1827027)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 8264952076524132401176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 1071941933398343700) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 134153707094086) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 92369916772382) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957412) (lf 117658213859356) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 4899528713) (lf 891820488761327684) (lf 4899528713) (lf 4899528713)) (lf 1675403389523623988)) (node (node (lf 97316511015053) (lf 900825489529700416) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941189365777) (lf 100067101294636) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134419) (lf 130851279847436) (lf 14430134419) (lf 14430134419)) (lf 3260681)) (node (node (lf 47830836371463) (lf 7379472327789397770256) (lf 47830836371463) (lf 47830836371463)) (node (lf 93694038668630720082395158) (lf 123158187999296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827031) (lf 130851950936086) (lf 1827031) (lf 1827031)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 819744752043212816) (lf 13355786375) (lf 13355786375)) (node (lf 1400995) (lf 116558433779736) (lf 1400995) (lf 1400995)) (node (lf 106115624304816) (lf 11811553307) (lf 106115624304816) (lf 106115624304816)) (node (lf 1908841) (lf 140753863966836) (lf 1908841) (lf 1908841))) (node (node (lf 11611021453) (lf 13087522846) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 100066161770526) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 1099005862830047336) (lf 114912455614601) (lf 114912455614601)) (lf 13798700558169410289718)) (node (node (lf 3422724115) (lf 13423370312) (lf 3422724115) (lf 3422724115)) (node (lf 797232803100295312) (lf 7379517380278345973806) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 90169483231246) (lf 1761367) (lf 1761367)) (lf 3391773)) (node (node (lf 100615985488007) (lf 105562780467216) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405158271937331224) (lf 882790748243132424) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942181) (lf 9445831926520331796502) (lf 942181) (lf 942181)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 7895918115861830975622) (lf 116557896908816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 1098963530357309448) (lf 516147) (lf 516147)) (node (lf 942147) (lf 108862657576996) (lf 942147) (lf 942147))) (node (node (lf 13355901063) (lf 954870333050617872) (lf 13355901063) (lf 13355901063)) (node (lf 10773132750418740527108) (lf 7822131141761518780444) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441906352) (lf 13288824902) (lf 140750441906352) (lf 140750441906352)) (node (lf 197919140266056) (lf 8560036937906308562980) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 6346382602072256233604) (lf 100066833752118) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 8265096195010743402526) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 9445363544462503018504) (lf 128107132035209) (lf 128107132035209)) (lf 16577650871)) (node (node (lf 14161191059) (lf 14227767331) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 7896071250339426730030) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 108861181181966) (lf 65426780905495) (lf 65426780905495)) (lf 3359007))) (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 84122707067016) (lf 7379409281792660979736) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575925) (lf 1071941932861472780) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 140748629475366) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325703) (lf 819738699561877528) (lf 92919001325703) (lf 92919001325703)) (node (lf 10846928735012479320070) (lf 94568469331996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495621) (lf 1062939682415673380) (lf 13490495621) (lf 13490495621)) (node (lf 200118431940652) (lf 9445615762534310641702) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 96216999387271) (lf 13087637548) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707655931444491223180) (lf 963870387090407478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730823) (lf 9445480638052814864392) (lf 16040730823) (lf 16040730823)) (lf 17181802684)) (node (node (lf 117108525670547) (lf 6641512492847125954576) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 7822320306140008218676) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839069209) (lf 6051207677487115059220) (lf 5839069209) (lf 5839069209)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 10478164998020038606868) (lf 94568200896536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 1107970730014720014) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 108864805060676) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793297612932) (lf 92369916755996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 7822284264148849655836) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023044231) (lf 891809493645049904) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986896979) (lf 9445831951809099235396) (lf 7986896979) (lf 7986896979))) (node (node (lf 44531361898509) (lf 954862082686738484) (lf 44531361898509) (lf 44531361898509)) (node (lf 131404458762415) (lf 7379481350381815316524) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712329) (lf 81373255860236) (lf 1712329) (lf 1712329)) (lf 3227907)) (node (node (lf 7822230220957683957892) (lf 6641539514444890226704) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675319459988) (lf 8265105215404137693238) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321693) (lf 9076536755975767752724) (lf 6510321693) (lf 6510321693)) (lf 3178809))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 999886538786652302) (lf 8264961083723387158552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 85222217941014) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 135253889826896) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652990688889487364) (lf 864780749256523806) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1400875) (lf 6420241643651337650206) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 1107993270875504708) (lf 7047028805) (lf 7047028805)) (lf 2007253)) (node (node (lf 114908697043081) (lf 954870336271843392) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783085) (lf 105564659515436) (lf 106114751783085) (lf 106114751783085)) (node (lf 7852433429) (lf 7231862344203410636812) (lf 7852433429) (lf 7852433429)) (lf 3244301)) (node (node (lf 100615582834835) (lf 7895990169053459496976) (lf 100615582834835) (lf 100615582834835)) (node (lf 855784546461073558) (lf 117661971955796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321745) (lf 7305649325995941199894) (lf 6510321745) (lf 6510321745)) (lf 3178821)))) (node (node (node (node (lf 286727) (lf 3359067) (lf 286727) (lf 286727)) (node (lf 7896026205551422750854) (lf 756690509505986584) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 698139315498287116) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 134151425392676) (lf 1876163) (lf 1876163))) (node (node (lf 13745036271623) (lf 9664225296) (lf 13745036271623) (lf 13745036271623)) (node (lf 88255274414894044026257412) (lf 774711505353801756) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 15972810779) (lf 680003) (lf 680003)) (node (lf 15638241481) (lf 891802890870915108) (lf 15638241481) (lf 15638241481))) (node (node (lf 17043571204103) (lf 123156577386563) (lf 17043571204103) (lf 17043571204103)) (node (lf 90671650296583557193433100) (lf 123155906297886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044945627757707400) (lf 9445399573259522048008) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17249001705)) (node (node (lf 15944596496403) (lf 1008923977362178134) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282405043) (lf 8265042160611307880494) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 134149948997646) (lf 135804116066455) (lf 135804116066455)) (lf 3490079))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 10268885128) (lf 86871619387416) (lf 10268885128) (lf 10268885128)) (node (lf 4094074909) (lf 698140415144149006) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 114361021104176) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 900803493190197272) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059377319) (lf 95667980976156) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504451858498) (lf 792724804284579878) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1941733) (lf 1098975073886732336) (lf 1941733) (lf 1941733))) (node (node (lf 11745239183) (lf 900827139535339566) (lf 11745239183) (lf 11745239183)) (node (lf 1433647) (lf 1008911880922333248) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 7305793433487435923464) (lf 14966907023) (lf 14966907023)) (lf 1720445433782452286)) (node (node (lf 117108525703317) (lf 7895891089861657165840) (lf 117108525703317) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 8265096207105371308084) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510157849) (lf 9932570644) (lf 6510157849) (lf 6510157849)) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3277175) (lf 10000343173) (lf 10000343173)) (node (lf 103364630364308) (lf 7895990173451506008088) (lf 103364630364308) (lf 103364630364308)) (node (lf 532543) (lf 747682760227078164) (lf 532543) (lf 532543)) (node (lf 9003074085041038983332) (lf 134153572876356) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 864780749122306076) (lf 1006739467) (lf 1006739467)) (node (lf 128104984289447) (lf 7822320292945868685340) (lf 128104984289447) (lf 128104984289447)) (node (lf 4899528773) (lf 1071953478740197424) (lf 4899528773) (lf 4899528773)) (node (lf 16577880275) (lf 9445831958406169002064) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 864791194952532022) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715651750) (lf 7379508371979579588652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027399313) (lf 9445408582657800060940) (lf 14027399313) (lf 14027399313)) (lf 3326211)) (node (node (lf 17044108140551) (lf 774711504548495376) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339772698647) (lf 7896107289032050409536) (lf 31339772698647) (lf 31339772698647)) (node (lf 794719) (lf 9445831925420820168724) (lf 794719) (lf 794719)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (node (lf 1335331) (lf 7896071238244798824472) (lf 1335331) (lf 1335331)) (node (lf 11806208975238779568176) (lf 1044920335768289302) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577847527) (lf 130857722298476) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 954852741804097566) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745468587) (lf 7084333437505344225310) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 1071965573368102982) (lf 5436416009) (lf 5436416009)) (lf 16443547861)) (node (node (lf 936828446616682632) (lf 12886237248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106114751783057) (lf 116559775957036) (lf 106114751783057) (lf 106114751783057)) (node (lf 117112149942421) (lf 792710503989641228) (lf 117112149942421) (lf 117112149942421)) (lf 3375377)) (node (node (lf 118208171548823) (lf 7822230214356251344912) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220062870) (lf 698136016694919176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140752589668560) (lf 6494001593950499291158) (lf 140752589668560) (lf 140752589668560)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31337759301641) (lf 6715317487938654404632) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 747682759690207244) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 11140530214) (lf 1892515) (lf 1892515))) (node (node (lf 79791760533807327459983364) (lf 734173610880778264) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517145063557) (lf 6420241642551826022428) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 16510050422) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 7305793448880598712356) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750407) (lf 878297596391964716) (lf 25840603750407) (lf 25840603750407)) (node (lf 90673421238059478307602444) (lf 900815594260594734) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027366541) (lf 9127264264) (lf 14027366541) (lf 14027366541)) (lf 17181884648)) (node (node (lf 46731190542357) (lf 14362894422) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 116559910174766) (lf 16308953267) (lf 16308953267)) (node (lf 1108003719927611542) (lf 738668407972724750) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 253979) (lf 1008898685709058072) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 792718756098211854) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 140749300564016) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111941) (lf 963853888912908312) (lf 110512261111941) (lf 110512261111941)) (node (lf 127004935774343) (lf 8264952078723155656732) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736550504384708614) (lf 936839992360697894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960495) (lf 9445669811227397324848) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938911367) (lf 11677319203) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841409253391) (lf 1008916278968844360) (lf 25841409253391) (lf 25841409253391)) (node (lf 130855843971214) (lf 8560181037701221892104) (lf 130855843971214) (lf 130855843971214)) (lf 211114890362944)) (node (node (lf 99516339626117) (lf 6420169578360718196752) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 778333) (lf 129752305074196) (lf 778333) (lf 778333)) (lf 3506479))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 7379508360984463310872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 891797948303196180) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 127556637229126) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 10940022812) (lf 11476770955) (lf 11476770955)) (node (lf 128104447385737) (lf 8265096193911231774748) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 114359611818040) (lf 57729796874311) (lf 57729796874311)) (lf 1675403390463148084)) (node (node (lf 10035389090457605750796) (lf 1008913531129298998) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959233624260750) (lf 7379517379178834346028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 9395699724) (lf 16309199059) (lf 16309199059)) (lf 3178761)) (node (node (lf 30238650327059) (lf 11275468816) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633258023) (lf 116561118134336) (lf 65424633258023) (lf 65424633258023)) (node (lf 778271) (lf 10066788374) (lf 778271) (lf 778271)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 774708755769425936) (lf 9597689991) (lf 9597689991)) (node (lf 417827) (lf 7896107267041817853976) (lf 417827) (lf 417827)) (node (lf 11806492703664705568816) (lf 11006148635) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16577781927) (lf 135255903092846) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940485) (lf 1008895937332641822) (lf 9731940485) (lf 9731940485)) (node (lf 15772016811) (lf 98966650126366) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 1107999867945271376) (lf 128106595147973) (lf 128106595147973)) (lf 7986896983)) (node (node (lf 936845489248239752) (lf 954873085252239432) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751733905) (lf 8264952088618760306734) (lf 106114751733905) (lf 106114751733905)) (node (lf 134154714497172) (lf 9445831921022773657612) (lf 134154714497172) (lf 134154714497172)) (lf 3277079)) (node (node (lf 100615985488019) (lf 100065222246416) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 738675560167014408) (lf 35737953558553) (lf 35737953558553)) (node (lf 17181712592) (lf 9445615753738217619478) (lf 17181712592) (lf 17181712592)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 1677893641) (lf 7895909108658213191704) (lf 1677893641) (lf 1677893641)) (node (lf 1466523) (lf 891797947766325260) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 129753513033766) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143287027277828) (lf 783709902542848024) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8412490009117514285188) (lf 7379472334386467536924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 90170355810340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857723322538) (lf 9445624768634053771300) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 9961448981879765196806) (lf 900814494413422636) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130304007577741) (lf 1008905283852566580) (lf 130304007577741) (lf 130304007577741)) (node (lf 13960249484) (lf 130851011411976) (lf 13960249484) (lf 13960249484)) (lf 16443613373)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579237) (lf 8264961099116549947444) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167561) (lf 9445615749340171108366) (lf 5839167561) (lf 5839167561)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 1269907) (lf 7084324427007554584600) (lf 1269907) (lf 1269907)) (node (lf 1548469) (lf 936833944174329870) (lf 1548469) (lf 1548469)) (node (lf 15638241477) (lf 15570108472) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261243017) (lf 10939990040) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707362447522) (lf 7896026204447548293148) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 1107976778201088038) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 7674737355146901635140) (lf 16040911023) (lf 16040911023))) (node (node (lf 6420178585566483398790) (lf 819754099167117364) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169870) (lf 14228455508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750363153) (lf 9445804897225986129928) (lf 53331750363153) (lf 53331750363153)) (lf 3162371)) (node (node (lf 6641530511650192507012) (lf 85771570872336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319574692) (lf 7896107283534492270646) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826971) (lf 6125057704176870785044) (lf 1826971) (lf 1826971)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 10551960982613777367054) (lf 98966247473176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575599) (lf 1153006726691160084) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 135253218738246) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 774708756708950046) (lf 24740957888523) (lf 24740957888523)) (node (lf 8560081976655523119240) (lf 123155772080156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259986953) (lf 936856485035114564) (lf 57729259986953) (lf 57729259986953)) (lf 2007283)) (node (node (lf 114908697059469) (lf 900825483422752832) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416622097) (lf 7379562415175108132908) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 134149814779916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3293449)) (node (node (lf 47832447049751) (lf 7822194185559232315408) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 116561655005256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038111) (lf 135249997512726) (lf 14967038111) (lf 14967038111)) (lf 3473729))) (node (node (node (lf 10134610055) (lf 864770297789153296) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 8265105198911463276568) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151792) (lf 11812429872) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1621353597059760200) (lf 140753998184566) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293049477) (lf 94569275613228) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 8265006123018195828766) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 1108013062084804712) (lf 128106595147913) (lf 128106595147913)) (lf 16577880279)) (node (node (lf 3422740499) (lf 963886874261880899) (lf 3422740499) (lf 3422740499)) (node (lf 864788446912544912) (lf 8264961095818015064110) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151175) (lf 91268994875406) (lf 5839151175) (lf 5839151175)) (lf 3440925)) (node (node (lf 118208171532423) (lf 7822320286348798918672) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405158271937314840) (lf 891797947497889800) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 827427) (lf 91270471270436) (lf 827427) (lf 827427)) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 155653) (lf 155653)) (node (lf 7896026205551489900690) (lf 117657408552976) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 1107970729612066824) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 114360215797796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13356032135) (lf 963877532305375248) (lf 13356032135) (lf 13356032135)) (node (lf 10773348927599370608674) (lf 7895918118056491204636) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 565315) (lf 13959913552) (lf 565315) (lf 565315)) (node (lf 197919140249672) (lf 792723698129174564) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1171471) (lf 105564391891008) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 116558836432926) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747652) (lf 78074452492296) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1112522164304265398)) (node (node (lf 14161207443) (lf 14228414548) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 8265006131814288850990) (lf 3557187603) (lf 3557187603)) (node (lf 135804116164807) (lf 114358739402766) (lf 135804116164807) (lf 135804116164807)) (lf 3408159))) (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 84122707067016) (lf 7822131139562495524888) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575917) (lf 1107970729880502284) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 11811618864) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 864780748853870616) (lf 110511187370119) (lf 110511187370119)) (node (lf 10847144907794593103878) (lf 7084333436405832597532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295801989) (lf 1071946881670430756) (lf 14295801989) (lf 14295801989)) (node (lf 1941739) (lf 9445624769733565399078) (lf 1941739) (lf 1941739))) (node (node (lf 9731956871) (lf 810743601377476654) (lf 9731956871) (lf 9731956871)) (node (lf 8707709976289488486540) (lf 1008906383364194358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027382927) (lf 9445525674049088651272) (lf 14027382927) (lf 14027382927)) (lf 16376496316)) (node (node (lf 117110136283283) (lf 7084234350616960499728) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 7896107282434980642868) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256201) (lf 90169885884436) (lf 6510256201) (lf 6510256201)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3342709) (lf 4630683653) (lf 4630683653)) (node (lf 10478164998020038606860) (lf 7084333434206809341976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 1153006726288506894) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 114362363281476) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399558) (lf 774708756574732316) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 7896071240443822080028) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 936845489918836784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577896691) (lf 9445669823322025230406) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 1008905283517022260) (lf 26939175854089) (lf 26939175854089)) (node (lf 96218744414351) (lf 7822203208151649861676) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843409) (lf 6051198665889813790732) (lf 1843409) (lf 1843409)) (lf 3260675)) (node (node (lf 7822230220957885309060) (lf 7084261372214724771856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 792714902036152340) (lf 6241820701) (lf 6241820701)) (lf 3211577))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 999903581552459926) (lf 100065759117336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864796144030826654) (lf 882790749182656534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577798375) (lf 140751448047696) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720907) (lf 864777994370547742) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485291) (lf 7084324430306089467934) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 1153029267149291588) (lf 4899512329) (lf 4899512329)) (lf 2007221)) (node (node (lf 114910844559501) (lf 963875879145463872) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524526737) (lf 7822320301741961707564) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135043605) (lf 8560027917512914272268) (lf 64327135043605) (lf 64327135043605)) (lf 3293453)) (node (node (lf 118207768879251) (lf 95667175669776) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220161190) (lf 123159530176596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8657838161) (lf 8560027923010472411158) (lf 8657838161) (lf 8657838161)) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 698140415009931276) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 135250937036836) (lf 1876131) (lf 1876131))) (node (node (lf 40133315338247) (lf 13087408144) (lf 40133315338247) (lf 40133315338247)) (node (lf 99517413531813) (lf 954855490448949276) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 15973179502) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 1044925280483213348) (lf 15638241449) (lf 15638241449))) (node (node (lf 25839664226311) (lf 1376419) (lf 25839664226311) (lf 25839664226311)) (node (lf 90673421238059478307651620) (lf 783720904437121068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747592) (lf 9445408580458776805384) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17248985321)) (node (node (lf 29139004465171) (lf 14362001443) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 109962840309806) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 135249460641806) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522847))) (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 10268868744) (lf 900812294651969560) (lf 10268868744) (lf 10268868744)) (node (lf 4094009373) (lf 10403037198) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 130853695766576) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499205) (lf 954852741401444376) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218610196615) (lf 7379508363183486566428) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027664485213765386246) (lf 91269867438118) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676909) (lf 1107982273275691056) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911371) (lf 963865988708352046) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 12886278208) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040648847) (lf 7674728314962298044424) (lf 16040648847) (lf 16040648847)) (lf 1720439936224313406)) (node (node (lf 99516071190661) (lf 83572547584016) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 116560312827956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549285556453179416) (lf 107762072190996) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3506477))) (node (node (node (lf 11074084997) (lf 3309943) (lf 11074084997) (lf 11074084997)) (node (lf 103364630364300) (lf 8264925054926368129048) (lf 103364630364300) (lf 103364630364300)) (node (lf 4228309039) (lf 792718756500865044) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 135253084520516) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 954852741669879836) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402121) (lf 7896107269240841109532) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 1153018272033013808) (lf 57729259987013) (lf 57729259987013)) (lf 16577880243)) (node (node (lf 44531361882121) (lf 864791188510081078) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781442908838841073806) (lf 7822230229749414133804) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206673) (lf 90169349013516) (lf 15101206673) (lf 15101206673)) (lf 3350935)) (node (node (lf 30238650343447) (lf 783718703803252752) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 109964048269376) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338079) (lf 90170020102166) (lf 6510338079) (lf 6510338079)) (lf 3391803))) (node (node (node (lf 2617434119) (lf 878285499884830736) (lf 2617434119) (lf 2617434119)) (node (lf 303139) (lf 8265006119719660945432) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241712) (lf 1071941933532561430) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911047) (lf 135255768875116) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246859) (lf 954849988058832926) (lf 10537246859) (lf 10537246859)) (node (lf 11611234443) (lf 8264925058224903012382) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1044949473161969744) (lf 57729796874249) (lf 57729796874249)) (lf 16443547829)) (node (node (lf 7674638247921714299016) (lf 12885450816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751766697) (lf 117659287601196) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470204565) (lf 9445525676248111906828) (lf 134704470204565) (lf 134704470204565)) (lf 3457297)) (node (node (lf 100615582834823) (lf 98965710602256) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 698139315229851656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313232) (lf 792716001547780118) (lf 15101313232) (lf 15101313232)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1677910025) (lf 7084252369413516525592) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 792718755963994124) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 107763280150566) (lf 1990891) (lf 1990891))) (node (node (lf 9740205138888510980100) (lf 711652308504789016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229469349) (lf 6641602571436743295004) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910847266882) (lf 17181139072) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040960235) (lf 8560172045895129923620) (lf 16040960235) (lf 16040960235))) (node (node (lf 81604190059559036492267526) (lf 810742501865848876) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390292645) (lf 963865989043896366) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513037) (lf 107761266884616) (lf 15906513037) (lf 15906513037)) (lf 17181868264)) (node (node (lf 46732801155093) (lf 15033172003) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308920467) (lf 8265105211006091182126) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553853078) (lf 7231862345302922264590) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260709))) (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (node (lf 221203) (lf 11275534360) (lf 221203) (lf 221203)) (node (lf 1581245) (lf 85221681070094) (lf 1581245) (lf 1581245)) (node (lf 6778560549) (lf 13153894456) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001391241) (lf 963877532842246168) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059360903) (lf 98966515908636) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430052551) (lf 1044926383417786406) (lf 14430052551) (lf 14430052551)) (node (lf 7449927727) (lf 9445831940813982957616) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671480967) (lf 11678277678) (lf 10671480967) (lf 10671480967)) (node (lf 61026049810471) (lf 13423149128) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783577230) (lf 9002902895471056437256) (lf 130856783577230) (lf 130856783577230)) (lf 2105569)) (node (node (lf 117108525670533) (lf 6641530507245635469328) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460757) (lf 7822284278442500816950) (lf 134702859460757) (lf 134702859460757)) (node (lf 761883) (lf 134150351650836) (lf 761883) (lf 761883)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 7822230218754297856024) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516143) (lf 936833944576983060) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 129755660517446) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289417) (lf 116558702215196) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120453641) (lf 130852286480440) (lf 44535120453641) (lf 44535120453641)) (lf 13724904574675183108148)) (node (node (lf 10035389090457605734408) (lf 12215148598) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1450033) (lf 7822239236948668891180) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 108861046964236) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 47830836371475) (lf 6420241635954756255760) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633258007) (lf 8265105220901695832128) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101321431) (lf 108861718052886) (lf 15101321431) (lf 15101321431)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 10134560903) (lf 10134560903)) (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 11806492703664571351088) (lf 11007123492) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15503777959) (lf 140753461313646) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 10940039198) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 7379517371482252951582) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 1153035864219058256) (lf 110514274869385) (lf 110514274869385)) (lf 7986896951)) (node (node (lf 1204243) (lf 963880284506996808) (lf 1204243) (lf 1204243)) (node (lf 7084346957107568115856) (lf 98967723868206) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1098995421161226388) (lf 82472901722126) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326231)) (node (node (lf 118208171532435) (lf 7379562399781945344016) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 747682759421771784) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 9445624760937472376854) (lf 843877) (lf 843877)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 3825410069) (lf 8264843990133075312664) (lf 3825410069) (lf 3825410069)) (node (lf 1400987) (lf 936833944040112140) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 130853024677926) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432583) (lf 810737553325326360) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526037914533249156) (lf 7822194192156302082076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910645915652) (lf 882795697320525860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 792724797640802342) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 900827139401121836) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 12080971828) (lf 130303739076749) (lf 130303739076749)) (node (lf 15839395980) (lf 135249057988616) (lf 15839395980) (lf 15839395980)) (lf 17181868268)) (node (node (lf 99516071190675) (lf 5756068777307456864272) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579221) (lf 100067638165556) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167513) (lf 9445669792535699652622) (lf 5839167513) (lf 5839167513)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 1269899) (lf 7379472332187444281368) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 1044920335231418382) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 16375513144) (lf 15638241445) (lf 15638241445))) (node (node (lf 6198790635083801870468) (lf 10201096216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 8264961085922410414108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 1153012774474874918) (lf 15503909063) (lf 15503909063)) (node (lf 131407344877742) (lf 9445624786226239815748) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1187857) (lf 864790095440904244) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 1008923975550238806) (lf 97318524477583) (lf 97318524477583)) (node (lf 184724396580936) (lf 9445831918823750402056) (lf 184724396580936) (lf 184724396580936)) (lf 3187075)) (node (node (lf 7822122132367603810436) (lf 756691608480759824) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098981675319574676) (lf 109963377180726) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728667) (lf 738671706507608084) (lf 1728667) (lf 1728667)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 105014031999119) (lf 7084369463003828371480) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 738675561106538518) (lf 12953575583) (lf 12953575583)) (node (lf 7986798663) (lf 140750776959046) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957921293) (lf 783715955963707422) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 900812295054622750) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416069) (lf 1044942876092203076) (lf 5436416069) (lf 5436416069)) (lf 16443662517)) (node (node (lf 97316511015049) (lf 900827140743299136) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416605713) (lf 7822284272944942678060) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 135249326424076) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 84022336846697872777953286) (lf 94567664025616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 117661166649416) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826975) (lf 6125057705276382412822) (lf 1826975) (lf 1826975)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 11208351879) (lf 11208351879)) (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 458779) (lf 140750441922748) (lf 140750441922748)) (node (lf 197919140266084) (lf 747687701855387684) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10537246853) (lf 107213927809068) (lf 10537246853) (lf 10537246853)) (node (lf 24741897609229) (lf 105563719991326) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 1153055655428358260) (lf 128107132035269) (lf 128107132035269)) (lf 16577880247)) (node (node (lf 82814444134824463330082835) (lf 963886881576763476) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 864788446912512144) (lf 100067235512366) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 7986667591) (lf 96766553096206) (lf 7986667591) (lf 7986667591)) (lf 3473693)) (node (node (lf 118209782210711) (lf 7896107262643771342864) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 936833943771676680) (lf 516157) (lf 516157)) (node (lf 942183) (lf 96768029491236) (lf 942183) (lf 942183)) (lf 3211601))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 90119) (lf 90119)) (node (lf 7896026202252887867526) (lf 123154966773776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 1153006725885853704) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 127554355527716) (lf 1892581) (lf 1892581))) (node (node (lf 7305658333200028598407) (lf 1008913528579162128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10773348923200854310916) (lf 8264852999531353325596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 15570526312) (lf 581699) (lf 581699)) (node (lf 15638257865) (lf 9445525689442251440164) (lf 15638257865) (lf 15638257865))) (node (node (lf 17043571204107) (lf 123156577386531) (lf 17043571204107) (lf 17043571204107)) (node (lf 33538124849165) (lf 8265105202209998159902) (lf 33538124849165) (lf 33538124849165)) (node (lf 936859236700815496) (lf 9445372551661757775880) (lf 936859236700815496) (lf 936859236700815496)) (lf 17249001717)) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 105564793733166) (lf 7717953587) (lf 7717953587)) (node (lf 118211661586583) (lf 127552879132686) (lf 118211661586583) (lf 118211661586583)) (lf 3440927))) (node (node (node (lf 1204363) (lf 3260777) (lf 1204363) (lf 1204363)) (node (lf 10268885140) (lf 7895918115857467949080) (lf 10268885140) (lf 10268885140)) (node (lf 4362575901) (lf 1153006726154289164) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 107763951239216) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111943) (lf 864774695835664408) (lf 110512261111943) (lf 110512261111943)) (node (lf 10847144912192639614982) (lf 7822203199355556839452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 1098968479434702884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726061) (lf 9445669805729839185958) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938927759) (lf 864786796906020910) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 12215189558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730767) (lf 1098953083654176776) (lf 16040730767) (lf 16040730767)) (lf 1720445434319454270)) (node (node (lf 86321931657349) (lf 7379382255796850196496) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 109963242962996) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510256153) (lf 91269397528596) (lf 6510256153) (lf 6510256153)) (lf 3375405))) (node (node (node (lf 4630814725) (lf 3162487) (lf 4630814725) (lf 4630814725)) (node (lf 103914386137229) (lf 7379481339386699038744) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 10403086356) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 127556503011396) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399556) (lf 810737553593761820) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 8265006121918684200988) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 1044931880975925296) (lf 1646665) (lf 1646665)) (node (lf 16443662547) (lf 9445831952908610863174) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898505) (lf 12080930868) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 8264925065921484406828) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712273) (lf 9445399575458545303564) (lf 1712273) (lf 1712273)) (lf 3285391)) (node (node (lf 1237015) (lf 7379409277394614468624) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 8560172037099036901396) (lf 1826911) (lf 1826911)) (lf 3277113))) (node (node (node (lf 1543626759) (lf 3178881) (lf 1543626759) (lf 1543626759)) (node (lf 999903581552459918) (lf 7379562404179991855128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 891797948437413910) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 130857453863016) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 900809546275553310) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020251147) (lf 8264916051025648255006) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 936857584546742342) (lf 57729259970569) (lf 57729259970569)) (lf 16443547829)) (node (node (lf 114910844559497) (lf 1008911880586788928) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783081) (lf 109962706092076) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974726246480931749908) (lf 9445471633052583362572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162383)) (node (node (lf 87421443301511) (lf 7084360451406527102992) (lf 87421443301511) (lf 87421443301511)) (node (lf 1107989974220161174) (lf 123159664394326) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12987084341976450695248) (lf 8781388851895389683734) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 31337759301653) (lf 6420169582758764707864) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 10403020812) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 140748495257636) (lf 1990887) (lf 1990887))) (node (node (lf 40133852274697) (lf 734172511369134104) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119098552453) (lf 1008898685977493532) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 16375832692) (lf 1630403) (lf 1630403)) (node (lf 15638012073) (lf 1071946878650089508) (lf 15638012073) (lf 15638012073))) (node (node (lf 25840603766799) (lf 1597608) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421184014633310388236) (lf 1008900885806055468) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044949476249731208) (lf 91268592222216) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 17181884660)) (node (node (lf 46731190509587) (lf 14362632278) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 7896161322331974303790) (lf 16308936883) (lf 16308936883)) (node (lf 999917328870719638) (lf 140747018862606) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 1269787) (lf 954855490180513816) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 738675560569667598) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 134152230699056) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 954846689523949592) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005338443943) (lf 7822230220953321111580) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736542807803314182) (lf 882796796832153638) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941677) (lf 1153018270220484656) (lf 1941677) (lf 1941677))) (node (node (lf 10671480971) (lf 1008901984982138926) (lf 10671480971) (lf 10671480971)) (node (lf 61026184060967) (lf 954873083440300104) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783577286) (lf 9445615746041636225032) (lf 130856783577286) (lf 130856783577286)) (lf 2105473)) (node (node (lf 117108257235077) (lf 756690508969115664) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025196665124454420) (lf 8265105214304626065460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549291054145536024) (lf 108861583835156) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3359023))) (node (node (node (lf 13221568645) (lf 3342711) (lf 13221568645) (lf 13221568645)) (node (lf 846763051944411276) (lf 95667712540696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 85222083723284) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 140750642741316) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 954870333855924252) (lf 5033287691) (lf 5033287691)) (node (lf 97318121808009) (lf 109961632350236) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 107762541953080) (lf 40136939708425) (lf 40136939708425)) (lf 1108019665060905138)) (node (node (lf 44533509398541) (lf 954863182198366262) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959783715651726) (lf 8264952087519248678956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399313) (lf 91268860657676) (lf 14027399313) (lf 14027399313)) (lf 3514795)) (node (node (lf 47830836387863) (lf 900812294115098640) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 7896161332227578953792) (lf 65424767508503) (lf 65424767508503)) (node (lf 778327) (lf 91269531746326) (lf 778327) (lf 778327)) (lf 3473723))) (node (node (node (lf 4764917767) (lf 92369916657680) (lf 4764917767) (lf 4764917767)) (node (lf 319523) (lf 105563317338136) (lf 319523) (lf 319523)) (node (lf 11806492703664705601592) (lf 1107970730551590934) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 140753327095916) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 963859941058854942) (lf 11610988683) (lf 11610988683)) (node (lf 15772000427) (lf 95668115193886) (lf 15772000427) (lf 15772000427)) (node (lf 7047028745) (lf 1071971070926241872) (lf 7047028745) (lf 7047028745)) (lf 16443416757)) (node (node (lf 936845489248256140) (lf 13087801408) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318390276241) (lf 123156845821996) (lf 97318390276241) (lf 97318390276241)) (node (lf 134154714497220) (lf 9445669791436188024844) (lf 134154714497220) (lf 134154714497220)) (lf 3490067)) (node (node (lf 118207768879239) (lf 7379517363785671557136) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 698140414741495816) (lf 35737953558581) (lf 35737953558581)) (node (lf 17181712606) (lf 9076590800270807924758) (lf 17181712606) (lf 17181712606)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 3825410071) (lf 7379400274593406222360) (lf 3825410071) (lf 3825410071)) (node (lf 1564827) (lf 85221546852364) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 108862791794726) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143286557491204) (lf 92369916723224) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6641602578041397330052) (lf 6715389547731715719196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 747687708499165220) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726059) (lf 9445615761434799013924) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961376916589078724614) (lf 819749701120606252) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318390243469) (lf 11678318638) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906414733) (lf 108860778528776) (lf 15906414733) (lf 15906414733)) (lf 17248985325)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (node (lf 8929043885775664726162) (lf 117659421818926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 7305649321597894688782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 1286299) (lf 6420241640352802766872) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 882790748645785614) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 13288128568) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 1008895936929988632) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875364007) (lf 7084369465202851627036) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 1071947981182058534) (lf 15503794375) (lf 15503794375)) (node (lf 1648378493627318318) (lf 9445840948013237714992) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11745222791) (lf 11677491246) (lf 11745222791) (lf 11745222791)) (node (lf 61026049777679) (lf 963886879764824148) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783495310) (lf 9445624753240890982408) (lf 130856783495310) (lf 130856783495310)) (lf 2105537)) (node (node (lf 117110136348821) (lf 6715317483540607893520) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 8265006136212335362102) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765570287955020955674) (lf 135249863294996) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 7896017195049270280216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516127) (lf 1044920335634071572) (lf 516127) (lf 516127)) (node (lf 7986864231) (lf 130855172161606) (lf 7986864231) (lf 7986864231))) (node (node (lf 765696608578928779) (lf 13087506460) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 792726454291169416) (lf 8265105201110486532124) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7047028807) (lf 135250333057080) (lf 7047028807) (lf 7047028807)) (lf 13724904574675183108148)) (node (node (lf 79724190736521) (lf 13087719478) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622125) (lf 8264961094718503436332) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 127552744914956) (lf 16309215443) (lf 16309215443)) (lf 3227913)) (node (node (lf 30238650327047) (lf 6641602564839673528336) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843423) (lf 114359276273686) (lf 1843423) (lf 1843423)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 878297594512916496) (lf 11208302727) (lf 11208302727)) (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 11141341222) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266164902) (lf 135256305746036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537279629) (lf 10603749406) (lf 10537279629) (lf 10537279629)) (node (lf 1417261) (lf 8264961087021922041886) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 1071984265065775208) (lf 128107132035271) (lf 128107132035271)) (lf 7986667575)) (node (node (lf 1543675923) (lf 13423108168) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544936) (lf 7084369475098456277038) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134154714382484) (lf 9445408583757311688718) (lf 134154714382484) (lf 134154714382484)) (lf 3375389)) (node (node (lf 118209782145171) (lf 7822284257551779889168) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405154423445291032) (lf 85221278416904) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 876645) (lf 9445669796933746163734) (lf 876645) (lf 876645)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 3825410057) (lf 85772107743256) (lf 3825410057) (lf 3825410057)) (node (lf 855787295240175770) (lf 1044920335097200652) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8929278100447367282850) (lf 134151559610406) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454791) (lf 810731500307120152) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412526040113556504708) (lf 7895981168451274506268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295834821) (lf 891802896575283236) (lf 14295834821) (lf 14295834821)) (node (lf 1639370194860933164) (lf 9076590809066900946982) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 96216999387275) (lf 954870334929666092) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936768500368374268044) (lf 900819992307105846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15839297676) (lf 140746616209416) (lf 15839297676) (lf 15839297676)) (lf 140753864851644)) (node (node (lf 117108257235091) (lf 756688309945827344) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 8265006135112823734324) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272585) (lf 9445831922122285285390) (lf 6510272585) (lf 6510272585)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 1286173) (lf 7822194189957278826520) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 1062934733740933134) (lf 1548461) (lf 1548461)) (node (lf 16443613413) (lf 16509747256) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 13087473688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 100066027552796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430036103) (lf 96760781733915) (lf 14430036103) (lf 14430036103)) (node (lf 7986913395) (lf 9445669822222513602628) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 900818892459933748) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221927) (lf 14362673238) (lf 131403519221927) (lf 131403519221927)) (node (lf 184723389874192) (lf 78074720927756) (lf 184723389874192) (lf 184723389874192)) (lf 3195139)) (node (node (lf 7822230220957885309074) (lf 6346391609265000529936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098977826827436180) (lf 8265096208204882935862) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14899888282) (lf 8560027921910960783380) (lf 14899888282) (lf 14899888282)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 122606218043535) (lf 7822239225953552613400) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292335) (lf 747682760361295894) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 127557308317776) (lf 7986798631) (lf 7986798631))) (node (node (lf 80999653353768227677749252) (lf 810737553727979550) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915957384) (lf 1008898686111711262) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729796874309) (lf 1071964473856475204) (lf 57729796874309) (lf 57729796874309)) (lf 16443662517)) (node (node (lf 114908697059465) (lf 954868685058244672) (lf 114908697059465) (lf 114908697059465)) (node (lf 1369121227842879504) (lf 7896071249239915102252) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7852433477) (lf 140746884644876) (lf 7852433477) (lf 7852433477)) (lf 3178765)) (node (node (lf 84023517546404981246148614) (lf 7379481334988652527632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 123158724870216) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 738672806019235862) (lf 1843297) (lf 1843297)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 900809545336029200) (lf 13355835527) (lf 13355835527)) (node (lf 29140078338053) (lf 123155503644696) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231151792) (lf 1269816) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1621353597059760200) (lf 7231871364596804927524) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11610988677) (lf 95668787241006) (lf 11610988677) (lf 11610988677)) (node (lf 59926403964965) (lf 7896107270340352737310) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 76974940848136) (lf 114912455598217) (lf 114912455598217)) (lf 16577781975)) (node (node (lf 10134659219) (lf 1008922875703066708) (lf 10134659219) (lf 10134659219)) (node (lf 864788446778294416) (lf 7379562416274619760686) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5839052823) (lf 9529917454) (lf 5839052823) (lf 5839052823)) (lf 3490077)) (node (node (lf 118209782145159) (lf 8265042144118633463824) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 1044920334828765192) (lf 499763) (lf 499763)) (node (lf 843843) (lf 11006312484) (lf 843843) (lf 843843)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p30749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39e470783a91b7136867e48dab042e36827e4c21d0422374a7e3c17f03753f1601380ed1ded1eae41e87aa9f87194c3404fc18c920a7a7dfc56b0b7d3ef634a86bc9f7703440814fb9825e00c26ebc3a51bad3ede22f83e29f6b18740184fb382fe080a7d8c6070c121af27d7c7d510550a1e136803f06120a1a7d6c17f03813eae0db83bc9f53034409d4fa78bb216fa160c2770ce60b02241c45b09053e961b680c68fa710243f087d290bf0f6c42f87c190a21f02133c46304cd093611b824c9f47154c367483f90aa20fa176c27905da00c27c1c0651f053e861e682a68e7b1d4c39e87ef095d3e7e011861e9f3b1984257c487095d0d0e1a186bc9f37121c03884b09f331b5c7cbc795108720dc4214f958716107a7c9c2770cde187a7c8c2a71f1f3bb43a94d01829e05446804f8d812a1e463c88f8b90aa1d523dcc8490f713e2633f82a51f0f3bb44104801902620027c2c8530f693e0e24384af1f0302547bfc7ef10a61d4a7bec04f094d3dee30f86cb0b7d0a2e1368f2905153de6213846e8933121424c4f77890e12aa7bac8530fdd3d9e13682869e7f01cc03c85309e7b121431384df09313c7e3b187928bdb175c2f64ef38d8e16fa72ac3a30c52010c1444e178c4e138c3404dd784de01b41e582a51b9f0fdc3cd88530f85035617580d50275361e37787209b0705fc0de4d8183d6176c134482788c23bca3e3c49f0a351d1e119844f039a095a3a0c5e708e2206440d87dc84cb08e4132448385d60d8c1a744818dc61c920e2c7210e461b1431f861e837f06fc00c81c4818f120c2058480818b031c00a80c48e7f1d5418ac0130e821cfa046c5e70e56216440a408b8c7a0b1c348400b80c2018c032805f027a0234045814b1b9e209c6c18dd51c52385c02e833d1ee2394c13b87470c9a1f1c15c83df07ba38dc641800b00020df41bc846705ee10c41fc841f0f8a0c543a08e030f2235d631482868f8f01747b88e53001600041618e030f8e38da3a3c05d1ee2394c13b800b00020af41608e3705860f847018e5b0c5219443a34827829a018402f88271bae14946ba4827829a019402f88271b02361479f8e609b03209c02f85250a463622413cdcf02960534045808d027a018c02f805d001600046c08e2b1b0a386419e82770cea3dc415e8e5f0586193c71c8e050f8f18a43a3c6811046209c3a087470f221f1c14383f905ee119c1bd4d8181160234031805f00ba3cf46c08f671caa3dc42928d869cab09dc33a833d1b0e13dc1658e551ed93606046806300be3d9c247805d0cea14946168d81098a14847ae4e559caa0afa6c0c4f11e3e36027b9c5690b7d3dc613b866905960af27b7c393083d3db624784f70cce13127b5c38b07c93da67ab87c49e9f214c41048078e8e201c2d64f4b846e16fa72ac1f11459374641b87c69b9f052c030806300be01741e28e551e9e35d46e78dd1067a3cea72ac3c502960534046806300ca017c02e800b000239446c18e291c2e0cf413b82c10572193433786690586395c7298e030c523c7c3408f4b10461d043c882870612144472a4f4f829a018c02f8f4f1c323d9e2928d7a9e9f0f140a5814d00be017479d8f4f1c560cf46c24f4f80ba0f1479d8675091e052c031805f1ece3d3c27884c50bb2161c2928c2d0b7d3d9e1e2805d04ee19d415f8f3b011a017c79e833f067a0b2c6c48f1f1b0d3cf60a5814d00ca017c79e4f61891a3d827b2c48d04ea016c0184f638aa216fa7b0c543094d3d7e7ac86809067214c4194f5d8b0e16fa7adcc410b7d3d667ab88228fd7204c3f54f5790aa1e427aac56114e11e6602b83b703811d363a6879881af08f406b4f53906e201a7a2c5250a460d3a3a8c78d0bce1d4440e47839e8a1e0a7a8c6b1069d3d3e6c08e27067a38527a6c673057d3d2e7218f3b1c293d2613b82c09e8f05fc1004f4590b620527a1c1b5034600c27a0c19f035e00c279fc5270a5a394279ece2b1afa149471442678bba08e409c82669e7709dc33a82c09e731abc28f4f378fce1d8e42487629e3f193c78f4f2d846e3cb2417c849105d3cd63578b6e9e6721543f24f318cea0afa797c779102d1ea642b87a89e3308dc78c4f2d88660932795c36708f53ca63f588130f2d3c9e2d68f258fca21544024f238f7a21443bd4f218d1e1c4a78fc00d0002189c24c8f1d8d023c6e3f2885510453c66220824c9e2f0d9c23c4f1585d60d2a0dcc1b91e2712942bb4f11886211e2787c3ed1e1b10641a94f0b84f209ec20f4f0985d60c92783ca0106ba2d9a782c43f0d5e1c92781c7d90ef3215c3bc4f01851a10dc18f4eff8fb21eee42b87ba9dfb12442df487f910221fc0184efb87160bac21b841e9df310e40d484749def0934124843903813bd60d8822c9de708e40f482649de319142534eef8f1e3bb6429879a9dd7043c6be4ee990ca11b43efc7510fbd218643087b1907a1ec23d7c85b0f5d3b9e0bf80309dcb08e41334ee38aa215ca770c7d71dbf216c3c14edd90c61e2e40d878a8ed71dac42cc85b10b110be21784789db7216442d87d69db308dc080843d04993b5e223842704620d5c23880dd0fba09143a7c74f0efd092e11b81ab049511d611b824a88e711d41fe84729dab08c42e1842704853b4e11985cd0892095a768c0bb04593b3e1f9844508e53b3634d841d0b7d) (ReplayFast.packedGroup 6 0x422e16a908989d2381a83bc0e5006141ae39c80c6a0a33e74330832d204d40ae02086271e3a3cf27ecc1191fb20a92813c7f90f360a9280ec5331ffb0cfc7f8c66f05793a4e26e84d11d253f962578f7510421a0a42dc06910b53f86101820708c217747724fdf89d2134474c4fdb8cea13127e9c66709893e2608883149def08448154d759dfa41aa42dc6551fb5215e0318fd290ab136c7ef4853846e3bda428c6551f11026e32a809a909719647fe484980e23fc241ec4d720a120de02f9056903f198c821481b80c63ffa40cc06d204d204e2468fe4902301c480e480f890e3f82406c26d1ae9090e118824284a708cc129425984660962142c26d05090a0e1368282851309b4144424584620912120c231048112562428494892f121424b449d890a127212bc23304ad09561198254855309bc15442a384de0a8a258c48709610a9613782a48967121c25947e189c641da3c6c7e10f191e063f087808f9f206c3e7417d903605f23eac81b10311d2e3ea874a8f931f543e4475d8faa1d723a4c8130e911fde40987f68ecb204c3b2476d907a1db23dec8510f791f3642b87cc8e8b215c3a247d190b61f423dfc85b0f7d202e41b884a8fff21243ff476190aa1d8239dc8530e75181640f86048b6f20442db47d1901616da3e7c80f0b6d1f3640685b688131f44204476f8f9e10223a2c7cd081105f63b7817c80271d1400947438e86004a39dc73b00251d263a480128e971d2c009501980d64062800c07120010fae24783eaa02b136480a4fc184ea3f02143c62f050d3e760388f9c9b0308e46c0408b8cd2022a0c3c23b030d0bd613c82f4857b09dc15e42bb84ee0aea124c2370491093e11b824e853f09d414f429d84ea0a7214cc27505310a6e13a829a857309dc15c44c5891e13121cbc27b072d156e248855a852f09d414b42638472098a134c23904d1098611c82609e9b02047a6458b8ce2162a7b8c07d1ee13cee0428f3aa10f1954427508580d601c46c84fed883210541f244ab8ca6121c7f684aaa1070784018508182c202f283fc11d0061213e271884e865317dc35b42a78caa09bc83982a686470c8c2078328a0fb19147b985949fc7138c7f1507b8d6e17dc33e50798196046283bc0451fc53d3e0dd8efb804e040a3b9c65120e61dca3b4c6530ed23d3c7e147ef88be3bea3bfc77f0812206c3e847a5873207023cdc7d50f491da613784870f361fbc15384b1078a15e4103411790921da408b4f8984de0cbc7c4507588ce0fea427c0451c2e3c6c7f14775909e1dd204dc09b20e73e1c3404f4d84ee0f847a650718bb21642837c5dd0a5d3f8e24286271fc541b6781846aa0b3121c82c506b9de616fc0c2855aa0d3060c2df449b890a126a833c26f054d4096137865520493ff61379019066e3ff2832c6530e79418e09f8094a0c3194c257505f8bee19fa82ec0370436025a82dc131006141662bf84b09fd309bc7f450578caa3ffa82ac6270c9e19fa829c14b012941463128fc29f5f1d747d7867ea09f3ebc3ae504d9f16025a825c1770422077a824cf8f0121411e2c48584a08b14ac2df458b891e020c2c584c4a0870b54348400f801e0462046c5cb0119410623483f8905b2154416476790a61d9a41ac84910694086182862d20413e167c2835ea07f032408c503d825603123e5c85b0f9610227ffc26f1ffd40ee8169018a07340d40494ff18afe3fc281bc5f5095d40d63ae87d50ff212b624384ac9fe3121c3308ff1079640023f2c485043a1f927fcc68f017d3cc60388ff92001213613b8f3090131c0c1f448058442030a3f2c561008a16b4402880910aa204c3f2884d093617e437c50338dfa187a811c07120453fe67fc87a4a0631c0c2c944a7891a129a7f8cff1096140be257902d82323f5c3f9500f8fca2154038900e9f0b3e143cd502b808a15840bb849b03be1f8c3b8c8530ee140a61e786f8a04f17ec2fa902587960a9a811cff71fe2026a7fdc0651ff6025a04dc26f01354086349869e9ee30cf47b8501f8c22184c018501d890e0f5c7f090011fe33fc43fb45858b0a16fa80dc6590d6d406632c84aea02f0194257501580ca3fda809c5f51f0540462798690909f1f5442742bf84ee0afa423c853108d403e3f88f9ca01b3fec0494fa1800a077a04dc65f1f41026604c80010135402e3308f82a0131de43c2500785e6107a7c5cf8b0fc9401612381c2a00700ec7be500184de19841534f9184de084c1e58f9101313ffe19682a49ffb1fdc7f882a49ff71d747fcc7d50ff23e727fbc4870cba15f42584ff5867e3dc2415c82b0f493fce79987f09fe3204c3d146158c2a1af27f7c6230d013fb63408feb9eea20827f4c32f05493df624286310abe126a2cac48f09ea3df22c9c5930b7216527f3c5510b213f9636286450c3d3f8e2b0849a9de31234778477387ae1dca415c7d5105619f27f0c65d0b0612c27efcfc300ca20a47eec0970eb7204c3ad43eb8ce201e426243e987d2104c1f54e5584da39523b9c26f0ee53f6e13783cd054e3e1c3414fd98f3e3f5e42487689fab006400a82009fa709bc1528f8f012d1dce32a806d054d0f0e41b8772877f0f0c20683be9fa308cc2e584570e523b7412b4fcf8bb212d42c64f31810a3cc27e6c1ab0ae53f2e2eb85f08413087c10d8daa840b082401082049f93)) (q (ReplayFast.packedGroup 6 0x81406284c7213519c631680cb00820c140718f37093116c659f85a1146908166fd80c515ea02b406284c71bfa19c470340ad815a35e208bc5b11e4a125a056cdfb022e08145dd8e05018a09bc03484c71f3a35146b087f10ec23ccc24384fb1aca1dcc05681611a9a3524065804101c20c5424b823f02ea15740de4d65a1321b2c03a8dcd216229f410b8dfe8ee738140628d451ac213ec3b98dcd216237fc10b89aa9ac3131c7ce87f51ea61fc4799820d1ac208846e6857f0b5a16bc2af85e51c161c347074d619ac216c42d7855f0ac215f46e087091b8535862f28da51c1e01147be870d1c1535266d290a51a9935162808e008ee701d43b94bbb818a045c57ac4fb1c0520f67fb857d1fbd045e6fd8e07022e36f406241179bf6045c6bc480180da40923b9cfe101791b2e0249080822f381406284c709ea01a410286cb022e1dcc0b08e070caa1a0c41188211e663bb4833880107d635241e58d60900337841e58e888ee7045c03c8069017a012c7038af50ee5045e03c811702c2425470386550d06208c7998e01109e0fac6a2411780d201e405e80190092012c101820704a20f1408b8801107a35940a1899e8d97031403484f5098e1b2c703868310423bb46ff90251b991dce32a8dbb204a37844278da28d97088470386551c02213c6d24205818a1a3c102418183020fb2342cf8720ad19c657a9056840b381c10280c5098e19c46c88d9300da195481283cb0f461fdc15384c70c4e365427a90591b2d19c610280c51bf61a145dd8e890c4e326c32a8067098e1a04153877310420f147488eed1eea0a947ce83371d163a3c33886ca9777019c2638af520491a1626384f517761a147454bbb8caa0f2c5dd4205840a35e26dfc82118bb3dd47ce4205818a131c1028de51bba31746f18f9d1eea2084263868298bb37946ee865500d2317426384f51bbe37843388801078a417c365c5290b7e1b2c3824d638ca612bc7ba8821210908166b180c5014e02ec2638dbf19423a647418f31078a081c10281850bba16fa6dfc4c71b7a42747404bbb80d22eea6dec4c71c061a167ce8f750d09358e06280a70176131c27a8d629b773a3432a90969ac7381c6fd865500d23804400884f078a081c0bf8da49777419c57aceed0d09204e34a881294e720a4341483d907a39f474690871b7920f610e8dbb1a8a36fc32a902a9003189c15341179d2a39fc6b180690caa419c0a180cb022d15062a088010d050aa66d2821d1bfd031615480771d2620f416680c5018601247ed90b2907b422415480771fb6427a3cdc1a5030d1886312868087d7010479e42a99af237ec1f58e93107a42243108dcd1f3a1fe43cd866100d629cc8508af5078a0aa256ec631093529ce5398add03b60aa6154832d1bf90fae1f590911c0518866fd883d1d2642241f5909105aa380c03580c502c204f43308f9d0fe21fcc3fc8f331fae1e6c3108de70a664284331881f0c122bd41e282a906561af257acaf515fe07345dd4af583a2073c57a4de78afe29ca310cd490196046419b8de7103e188431d8de1216f010424c43eb9af242241f590b7107a373256ed0a11445216e5168b31039e2b721f5d08907d6216a82fcde51bba379c0348337054a1e7c77688351042417c35b47438e86046285fc1491bf9423e1968fd8a113381484780791fa6422285ec7ff0a7d3f7e3fa8f530b5d3a4e7ef8e93107a42c45ee50b79bfe37ec1e590b6a177118413050b79c0e37ec32a806920ce1e8c3fb8f9d1c05216e42d8dfea12f3a246de884f1d193f7e74980791fb63f4c1f590969d2738147ef90b71d2542e61668077018142de03c8fd31c02137c70347439fae1d0a85ac2c900ee3ff26f4c56113f5377e6f28ddf1bc237a46ee862700d2026a84bd0971bfd1a1641086838d0a17d434150b3a03a05ba858ce030afe3732857c6410a3942b62b68ef0a12301e47e94fdf9fbe01e48478e049fbf3f7c8488e04a153207c2994fdf9c0a42a403c8fdea15338148548fdea157327c2df50a9809e20f426283eb0c0e42a42534f0f88be3c3a854c2270ada1c42850c5dd04c540de3a487a2966740dc24c483d907a42824ffc6370d2120f68548075107a3f4c599804b0092013c4ff8e04a15301d441e8fd31666013c749ce931c09428603a8b331fc300647f049ff815227fc84ccd79028635324ffc9fd212617b42b889ff0b3227ea41ec075213220f46ff509980ea2ccc00c80af1fc13e1e7c39084822f045c3cf505780d2415a845c655054920064008828a10b189c33f4f778cda1312599cb331bfd366638a86c50e252cce03a8e051eee030c110883d1fa614cc84790930cc61a446d2863b0c7238042b883bf1c1615841d38ba2907b381470384e9211617b4701883d1e9a366241ec65309d242146fd84af20463dd45998e0d1042179441e8e0f0e0e382a845ce0709d242627bbc07521163ddc16a82cd1fa64282853c3b50add429601e90a38ac2125a850cd791c0637ec84dcdfd20a301ac8285027a04e3e727bbd08b21353666329868310423dd42578f7700d615f46cc509ba136427e6bc8e071c0642760358fe58ca63f9284dc0752133162c7ed90979af2216e7038dfb10b6383284ac17f1fc1424e2dc8530a11b117c1f2508b80ea3814845908d21233f4c847c4d11c05423616c8fdb1fbd) (ReplayFast.packedGroup 6 0x11f28a4c6470c861c928a3c0f71e5945163718720a2131cdc884514386d610ba8a0c4410e4517be39a85eea27f1104125513d81b23c62260c4c10a6544ee39a91398dca1c8289bc2b51f6d44d62258728a267116423c513182560d22078c73708620c6c06340e781e2039c018512f8242035a896c641094d44ae37881c707d11f0639a85f08f0f1f043c351298aaa061a893c12306910c6e78c831b0e45449639b80c6a24706a41de51218aa2163a07ac0f51e31447e0c483bea23b06c41de511b80fa00c239cc7390be3175c2f7454d8bae15342f8511981f20c9288bc459086a11f288ac4352211444e22b87291dba0962888c1910485443e23c8415064144360db84748f9f1f3c431510b8baa17ba884c36b08b611fa883c6f70e5144161b980c6a207071c880c6f107cd43fe1558348a1fb18f414c50fb88b211f2258c06309b2198404b8f7f096143e631a8e98a1ef08847d94f27843a15840228f27093543d631e804d053543ce84884fb03e2030a848c4fb2121404631d9010a1e340941d28f68a1df017c0a28090a1db086474a8791013143ae02390251e523df2773c07b1dcd43a633082a4a1cf3a640a58f8ca1cb17d415250e38eb6026286fc62900721d543a98f571dda2034144908b08520b9486f50e18072052c7c690ac8017025c0058098a1bf1954031908b20ce0e0c226833b0f621dba86ec6551665436e31e8690a09b00ec10f904d1ef9436601b905d1f163f8a56ec56515b9435e09e8f82841f01f410750d58caa1a0270bc6551c2d41de028900503863c2c83b50d38f4e0c42868c5230a39379e01b84e51bcd3e26029829a83bb1d4c3b88eed0eaa09bc74883cb02ee17fc1518f8903b9433e2768682a19b0e8c14150998c924262865c63307520244864c79105111e9631a87a4a18f0b1c14e46c98d920e5a862c051091a15b401880ed0385430e23483faa1831d646e883f6a00b014480243b38c92016c3f7429780ae0ecc14b843d1f8d42fe3ad8090a167015c32383b7053942c60a28f82a15b18a474c50a5812a29ce3ad8a72a147194c26d8039213f18a4844509d806a3e0a84dc03b012d418e01a805f20c5426602d84a6a12f00d4327814d21133ebc04a5087843e0262840c6351bcd41fe02d8ddea0e30164856505f8c663a626efc2c71bbd3fa632d8fe8a0b314fc3ff8756a0670c040715025874a40927ebc65b006a04fc7eb50258c660a2280ec63509313fde32c8ff6a03713f43484ff7806a05347c14ff387160f9a7f8c2891ed33da41fb4fe58cb60a927f0cc5d0ea52c7e1f483cb163d3f7e32d8063028e3f5e19b80951f4f3e3c1524fa38102377a7c3c67505793d7e01a813f1e6f017c80c8f7f01253cc603b80c29e4b134c33f4f1b895e3fcc24c4e8f80d23a3a74cc03f06023d9a74ac0451d270e8c1444e9180da0f2c8334e8f819605048474d939b26208a746c38b08be0f9a745c1b11dc53a260f281869d070b4c02680771bbd3a0631e829a9cff15447d34e7d8aa241c2703c0470c6a379c1d187ed0e9a0a226f3c5610935379662e878e9bc7138c6f0c6351ece3ca424d4ddf8cd218f43f7c2bf057a0a743f7829a9bbb27f44d381cf138d3736324829a9b870c5c14d4dc18422201e34b857f100e1fd26dec6551b7739546d1c6291ebd12ce3a587f90965365e2ec85349b2b17642c64d939eae0a22530c3e9042e0f2c5304d9180f213ec0604d658bba09926b0c04f0a020302591c3e907962c8a6a4c43908e93516023862918e719fc4118bbb9e661262599c6290d012bd632a90848f4b011c24d82890aba1e92342c6550d0920f6031905c904b15fc32e83cf0fc91fa63308071065e409a3b9c04521451b2e3378f488d8705fc83f8fb2841f0d1c7f841dd82ee083c0ee469780de41622f6c6db0c3d178635f8f7d0df2202c3f44005800a35e2069c69701a5150602085408b631eac3b745418a7e1ff43fd8f331eea2cca1c9c06b20320cc481642f587160ee2154c3931f45046e179861e819f16e429a40c59e361a0a056c5bb0a6100160628005095202b470282f50a8201dc80e90be818b031405680050952381417a854100ee16c424985050cd20afc15e806b04ee131c6ff80cf023638347a687731b9a02dc10b85ec823737fc41e820d042e0aa484a8dcc819f31cc03b8669057e0f1415e832b098e179470780cf0e163832067c5e50bc2178c035865d1fee15f43f987f51fae20d4405811b02321be406786010d86115c3e6885d20361caa2f6c5330bda1ae445c86ca8ee714cc2f686b9110e1b2e34590328b630bd40628e010a02381a2a0c2cd1c0d14f6254853285eb001403580c5098e3f92069c0d305e900160028bbb1c0500167018e05000a052405680c5098e14f42a084f50b6201dc26380b9029238046ff868310463ccc3f08da5212a373410b89ac8a7b03147028005017602dc0a489d2800b02b403b80c5098e38143b98af5217e42647018ffd0d9613ec27a884d1c1208347038e01078a193c313867b1046209479987ff0fc236941108dcd00ce14f4313882310423ccc3b88f3d092a00142cc81de95eb37f405680770ee63ff457a85331777031427d8e0695eb381406280ad0ee601dc7fe84c71c0613d47048e010c9e189c33d90bd10491dce1648dfc815b02b46bc42058dd215ba056cdfb015a))) (q (q (ReplayFast.packedGroup 6 0x42b43db91ac926f16ec2de90ab126e33aa8f3c93318f62fa46008bf3126f193c3149199215924ce8ca8c7b083a08ec20b823d1eca24cc5f48c0117f213345fd852517d60d3c0a083310a8e2792499c23d04763d9413a8c7b09ce136c60c8cd9091e00c4292805718a2052c01a8cdf083a08dc20b834f186e032c02f8331126e2c5c555893305262dd40c68191062a47963aa809097772eec3aa51e3868e325a8f0c23b047a477e7b2851aa3bb05440a58c1ca3b7052c60750a380ca428a8ecc09500ca320a8ebc145029630228eac5bb0a5d472603888508727032c0a08392a38b14b40b6502f80d640ba8cacc7b047608f48e2919517d22fe47b291c917e546568ca8c80a3a7148c66c51cf843e333a8cacc7b047608dc11e8f65239e304431480390d06208c4148f570eb60a248ca8399041a085410d8c0d1816474602c8fc6a39f472411e823b1eca29cc8e6c0350016087c64d5195a32a47328e4d0ad1eae47228e6c0990016054460e51c598f6471463f51c7847608dc02b81bca38b189c11d8237238e1a04427882310523ccc7ab875b238a2fa45f6804121f2126c7be8bf30aba300c02b91cb876e070a8e3d1c72393208c34151c78caa194c11d823d1e663d5c3f0868310521d6c8e28be917f62fd45f690f904ee2fcc02b848f0061471601d821f0132002c0a89195183946de34a8f92a35f189c3148cc100b632627dac23b047a186c7da51a180ca422610f8096a03f0e941e6893a98af08ec11e901e987f468414340df98f6037c6444c358f261d8c610852717d53086065814101c5037e61f80df235e2fc2136cc83099a321a06fcc0f184230fc019814b186a14748db80df0316149c61e418b80ca188c26d86532111037e032848702960c1401980cb238a471c66e805b00b2328462b826d050e1e3c3c987970e761d8c3ad80df031602428e3c14b099e19c28e2c62309b6194c7d79062a36f00cc2918ce9238a1d5428f805918a6149c61c91b721dd4716311823b0b7616f411e8f331eae0a1c8558f6519b2139c24c51bf89da14b467451a18f2e1d6c0054c35a342308461f862f1d321e5c3ad87930ec6052c182803301c6001c06590e70122136410f8cd10a5a30d28d8c4d909d6339a8d0c23b047a46c48df91a101120b5a8e1c4991f1602528dfc305082210741928b10a3630c14208841d064a2c448df8c2102960c1461f8033058e46c461780cb238647128d8c14b23621d5c293852d0ffe381464f84d50a7d4716019821f21dd470e3aa91c18ec2038a8dfd1bf058e326a8dfcc21029608ec11e820f19363d9404584c7186a19c466751bd90621fac24c51bb809a31d23dbcf570f6d46e68dc805b009e2fca8dccbf9009a32728dbc21919a146ce2928ceea347086464d4c21a346308463a51b1829600cc2dd85bd043e43bc0488c2f00ca42ac292851c984346cc8d18c8d0d26308431791b1050d46ce61f91a3191a30848d951b580c63fa28d9c693182218bc0198f6723631e4c417869ea34b08f411c91a4a35f013c28f51ad866205041af51978cd20af261fd1a3187d328e04a904f210930fe208841d064a30fc610823b047a46ba610cca3232e3082651c301060a328a868d0d106620cb465b50d18b7616f4618832f1eb5332611e823921a130fe61f8411083a0c9411d8417047a08e46648c1519963264184851d0a3e12340188277069632ac4898337186643462a3813a987f104420e8325047608f461f8cc9182a468c64c83090a3a147c246803104ee32ac868828719861e3c33080711dda0a9411c88db0a4e151c619810f10e5468e11d823d234130fe11d823d187e46867b2851e987f105c208841d064a468c8d68349187e08ec11e91b3236246828d9cc13181230441968303122546c6208841d064a30fc1828920a35f248c8d551a7847608f48d351ad8a4e14728d5c921006146a67c78094a34f0a6c13a860b0061467e224846e987f104420e8325047608f48cf8031184209d465183010a3a151c2938873028230fa8d2c15f0275468e11d823d04ee4686018919f891a147a8cec6531f05466e3868724a3333d5c411867c922708ec11e8913122200c28cbc3031821465604b90ef00ca30242928c1aa327073c12a4d878876361a1d9c675010a0eca8c8c1b10451463e2ed870303fa16428c6c27904ee0d228c5c5c3222107ee78c805122c907d60fa81fb006146262e582310b861f321a8c3b706a11bb6178834e8dbf1b7c376861ea30f11842ed81fd04c9461623081e904c1460e2ed81eb04c546062ed81eb04c945fe2e191789e5f170c8bc8f2f0bcd10063229071094e0c4e07e824e861f0c4c200830ea2fb216476f845722aa096435881050a6d45ee2ec85369f9f15442ec84b51f9e163c7e8c6f1038e3f428bcc42d01ba09128bbc4410e4145d60d483bea2db10941ab916ca24f103c20582ad224d45ce2a3851a86a3191c14f434d86a210541a651718bb207942c8516f835609228b6c2e5062145ae15583e8a2d306ac2b8516781ee3c628b2c44108e9458e07b8248a2c315640c3515f818e457622d8378a2b71cdc23e4f1788b63c5a8acc4bf0a61455e21a8722a2ab115c2e9872aa287190c14d461588b6450a307c60f0c29454e17c83aa9ea304147a851518dca0eea3d9c78b0f65453e21990faa29b151c0b7514b8866) (ReplayFast.packedGroup 6 0x66404c879105052ffe01a806517d52fde63d85491266096c5f680df0b7616f45ff90ab00ca00d48ee86371fee025465287530d2a3dd45fb4bff8a9247825fad0590129125e24b87531eea31ec180854901be24cc12d8bed0c6e2fd47fb91e1194a1a545fbc51b110a3e7464b4885891a104420d85bd110a3e4a5fac301047608f48ef8c9e892f31ec18082f70a924774499825b17da125c03280631962327c16391a700ae334462982190131125e63d80350a92477404a418f9e660c540c7849697db307c5ff8ced19d2477411d823d17da477c6504bed80ca135401a8beba026439a12dc93304b6321a2f0c4e10fc9096e11e823b091e178413b80310a92037c20d85bd0c6e096c34a8f930a36128c7ed86fb16971b6c36749d789ca13ac66d425b8a92096c28d49c78e060f9a12dc23d0476123c2f082770062152463d841d082216ec20d8f6509e6016418f853517d647744eb83b904b6162c11489c716960c0470290592399096e5f6841108360ee47ed85bb0b7a16440e3825b1e760f140f889c716960c048e68c4919361d648d18dd1148e0d5c1fc4b4b846e2a6c5a58a3d03222fbe10f8c4e938f104420d83b91822302c60b821905f30e8c529425b84720414117823702560aac4e389b913b227a44f7842b0706115c2e982f904b52fb67c3812b139d0be63c2874505f20bec60849d798f615242f08411083a08f411d8f65063e2fac8ee89d709d630724ebc5bb09e614d47ed823d0476123c13b803100b23d940198411083613ac7028c550602086c5f683b919a60e8c4eb8a39025607c479d4bed843616ec2de8c690b220184865870919e12fae11e823b091e09dc01880591eca124c5f491b906022fb4208841b17ee0ee41d18b5096e302547c78fe8939732cc2708cae9257018c8248fe8910f33bc2708cde8bc315242f0851a910b1b6c367870b0e411f9687c8f29203917862f0823b047a3d9433382d7202117862a4893318f6107411d8411047a307c5ff8ced196a052c2f08cf70fca33747b2831f19420b6c18091c513951f962f08cf700c6052c01a84e1012a1d543a98f331dda12642fa881b20291786031814b006a08ec11e832f1fd21e7c3d187b90eb60d7c04a830109c232847b28cdc8aeb05a44e645499266321c2a48c7b01be107411d8411082e08f431b8575063e09d47b2888517d230045fc8f8116e22fec2f0828f058e00c45fa834b065e132c1c9892b110e2faa2f0cc010cb208f411d8f6517f2010420e8411082e1a44263839317d6221c1a582bf078a17846028f4d0e161c0c5f78c0708f62fdc2bf846917ad178634884c70afa178460190b317ee1f945f64f81980208f411d8f65083a105c33486670cca315c5fa834b00ae0cbc5f68c0517f62fe42dd85bd0b1a15c42b0857d171d221644285490b763e0433385369f03221420e8549082215d418f80df0c6e2dc48ca4cc9982632dc658839318612dc613a823b047a123c27b8031051e1a42442c23d0476104420e8575063e3d94292893711092d6e01a803b18312216292823d0476104420e8575063e3d942a48c7b1902320c607803b00ca052c7c08c8d0a4a320c32c90168aeb037c63d85110aea476c2a480df0a2215d42a18c7b083a105c664834b069e022c29291d723ce221449b8b7118ea303c64a830108d22d6a442c70b1109332666491e78822105c23c51958b7614da664ccc918f605a487ec9e513f23c7e1ab89dc986b19647c14b71982e33446678c9b00ca18d48734887847a08e42a5813a910b149449b88851e0e2f32442c13d1926221464145758a922fa406f857518f5220678f80e28aeb2fe4600841d082e220461a834b186a2fd419788870e2e15d2443cbf70822105c603847b08d22e1a2bacbf704ea2fe42de8c03110e43f402b829317da15d42b283a716e143f611d823d127200c2443c411083643f444391a6986b104420d82c721fa469c372888780ae0ef2440cbf30c6a3a6431a830100821e4c3cb87630fd6308424c8beb0a4a132c5fd454998f6037c34a85490a22465431b91d3110e22045f48bf317f20c0487c803f1869220606f85230a2224dc44051d7807200d460848818a86037c34a863723a609dc3318c7b0822106c2de91e70e421c2c367861f0a4e151c8eb8880a3cf1b6c4bc861e910f198c1638886a3a7198c8e951959266321a80ac52d18790d4602b8350910f09d4208841b234e0a6400e80570dbe0ef22a4c9330a92321a442c0651f0240522a4c66317e2037c34a8411083a0c7c3218275232a15248e987210db61b9430f801d218d152629185bd0b761634331823d0476104420e831f1eca037c32182750d2a31ec20d870d0ade1b3c30f91d30a4e022c8eb854b0a92221c44285991105474e20e84170d7a149c1a4519588221c2c3848720926f139426c8cd89267037c8ca8933126e144429191e709ce136c8e951e797f613345fc49379266465463d823b047a46b47b2893717d22fcc5fe8301007e42b4269879317f61d8c2968c2117d524de27791949267465411d823d126624dc7b291ada35a139c2768cdaa35b2ff426f8bf8926f24cc8ca8c7b047a08e42778be918022fcc5fe8301215a053c3c987b9235a0d7c5f5832b02e604ea499d19518f6037c49991e709ce136c49b8511183124de49b8c8d0a4a144464e8c370602)) (q (ReplayFast.packedGroup 6 0x30346098c2509b6204239ecce91836339c01a84ed21490b6e2ba80ab00ba00940598c8905b6190c39e8ce9198630e460d80cb211e418c3a98eed0ece415c658811906560cc467586950c1e3e4a39ec0ab00ba02cc40784db0ca6427432984db18121cf44364c3d8c4e1262407c0ab00ba02cc6448cc7183e30f401a9049012a1d4c776880f18d6020465a8bf38cc2206a407cc89198e30f460f80ab20920e4c67b80b30aea02240e380870cde203c409c32b1f79203e644904900ba00d404a87530ece41e216dc575015601740598c8923ae425c04a87551eae0b6c6748cc317e6203464f42db995602cc8eb8c890aea425c8ce80ab01120b6c1598081016601748eb8c890aea425c04a87531eea1d547ab8023198e328460f8c3d18d643e48738393101e33743198cf719f6204c67c5097a12e136c824d04909aa33b284bcce9211f13b42738ce70a223362824c4db099e144466e4fd7985e40646524cab816602240b489d28aeb02ac042808905be15d260accb5196e41546574115987631a460e8cb310da00d4065832d022921b68318c0e8aeb02ac03f80b3011215d46638c15198a21b4276908e982b3054055807f18660214655805d191241247eb8523199541262738511198115d6055807f010a02cc044857517d24344824908f80fe12e4291816d139d412686884ed0a4640ae659832d187515d620b80ab00fe10740428349016602242ba4cc9999232aa7c2c0531f09405e2b183a714a9405602b8318801f003c0ef501386ee04ac0b54fe380a205aa7dac1f1044d3e3633489fe9f0f088405e4f858c860c7414d4f8182ae05740554f4d8d5e040a79fc23b047a185c30c80309ddf16ec79f43198632450a6d1c56d2395045608a875285470cb410983cb21de3e3c1514cef8c7a0b443484cd19dde3d9a651c4cf095d323611b823d0a8e040a629c0510205313e0b180490181306611d823d04ee02140184c119f1a3d9a605c2130131301626f902a98070cdc32d8fd8822b09bc3b38eed054a0a8c08a85ff03a61cea600c4ed0caa427a5ffc5d304b12ff626a91be97db46b46518cda923b3b842374913810a3e1a43fc7d908d521f62768629212d1f6e3d587da90db16ec29a47eba15a1ede3db835e885f413c7f7429189aa3fda136c32f1f0a3fa212dc4d91091037e10a857f096102ce0558c7b181e05040a58c2d00e62fc2055c0df18f6096c05585110fd60a44263850309f202cc13682c5181e32046438c8318ee050431391c9185a149c64640b381be096c05585110fd60a4405c80b318f6107411d8411047a10bc0188275063e244c439442f8156096c14884f901be14443f580bb0172140c2638c7b10da303c6408c871906189c5f68411082e0b1463b847918fe01c443e83f3054d0a4606f825b015614443f58411083a10bc18f828f18ae0a4413a8fb50d52187c24782d317ee25e2217c0df04b602ac28887eb18f608ec20b823d04da09d4321804d058a0b4c14f8031091e21fc2178bf712ba0d7448e487f891e144411d823d17fa2fdc43f4bfd883a105c0af8c2d06922fdc63b832d171909b606f80ab0a22320463d825b0156037c28887eb181e2fb420e8417008231d418090f90f261d8c610826c97db31d464087e5808e1f92136cc2d234a149c292834b059a09b2437c069211d1fae055825b18f6107420884170fd609d413b831f11f621bc1808bed234a149c1a54bed84ee304c20b918d18120cb447f486f846e230c13a8c1101ba151c43747eb84b62ff4025803317da31ec8dd8c0f1902311c85687970fd63f8a5fec23d0476243c0184bf784da32025f6cc870156096c06f841d0b76105c31b85030d22198c33486670696469429b447f8e6e11fa5f5c4cd0ca642124e3cda321592216018848f0a6102ae12d80ab04ee221248dc1f1138d150664a846918fd02ae12d8c7b083a104420b823d0472478418f891b17da15041a580ab027524ce27d8690815704f405589139266303a055c0ab1225150648d854117d52fce2dd85bd18360c048554bed923631ec2a08beb18ee0cbc6464beb8a5a320a5f4cc3d065a32d2586cc97065a30ba48dc417083a0d242dd891b0c2618644eac6bd0a69246e12d8885910a146a055c9d501562c32442c23b047a123402780308a832214208841d23c20c7c642825b18f6303c28d814f047608f4027803109a2246c63a83010a8202e4439491b923624ce1808c7491fb36fc86e4885891a146a2a4c41d082e08f411c813b0a5a0d2a2a0c23b047a23ec47e8030850712a48ea425b8a920a0c5fe825b19ce01943fe8c7b23ba30744998bed0b7614bc2988885201632cc2a08beb1c0922162a4825b050646c45fe47fd847608f48eb8f6516b50a0e2a4823b047a0a0c44291df17e51506163820e800f1324020853f0a821ff400391c0910b0a0c12d85490b7614bc208841d04fa0c7c5f48c7b0602037c499854904b62fb431b823b047a1a54331851b110a123424b84a32355125e16b86908507152412d91b118f615248ee825b0506306c032823b047a125c6088f6516b6306404a87551e66404c24c449780ca00e45fa42838a92146c24b8bf7091a104420e827d063e31ec2a491dd047608f4141803102e621ca141c411083a09f418f8c7b006a15248ee825b046e016425184a515362d945ff8c530326) (ReplayFast.packedGroup 6 0x19a42dd801501563ef41a382db0a2a14c20adc2f905b60054055805300aa00cc6448123195e325c6588065099e056c24b86511965056e00a80ab00aa32bc65884cf006632dc0ad8659216230c217cc2db002a02ac02a812319120a84031893705f2125c0ad90d10aea1d4c7768fe9054a19846754575802a02ac0288033012a025c10d8bee892f1a548e942f9802a02ac02a82db126e0a840298c89024618dc04482f90a0e198c24b43e18cc2409a17cc2a1006600540ad82f918721fa462042f980c6051404a87531dda3dd47f48f9d19d5056e20e8417069602ac11e823923aa056c09d42db802a02ac091808919120b6c15083e100c6199c029805100aa00cc00d801d191218dc4eb82f90aea312462a865182a217ae04a87551e6640722bac05513ae018c019905d0eaa1d4c7998eed1fd212640298c890bea18d4152881319490be64eb80631912314464e8cdb0436054482e892b21961d4c66f8ce11dda1a5430f86c519c6197c40d852d186d0b6e09180150156014c0288055083a10442dd8417083616f416d8c770aea13dc7b68f451e761c0c1dc85910ae207c432885eb193a333c8e782f88bd7086c7aa457585b60054055805300a201542f581510ae917ae09180150156014c16d80550066194410d80990eaa1d647998f571ba217ac6679081193517ae00a80ab00aa014402985750b7a15c40198837193a158456e8ca70e1a10442dd841708f617ac65484690bca2f4241bc3a3101a4094670870d21863392407c63521d9203631a8e948ca300540558051188d15d666d8c551c0a381c66943e18cce0054055805309ee0f8216dc4e505b50f8616b89fe85b70054055805100aa3144657821b002a02ac0298055193a01446288033083a105c4eb85251e8a333c61b8f3b074643bc1e290c08247322409182db190e13b4273880e85b7321c0918c8905b60f8401d880e87c3048c16d8bfd05b615d40918c890ca20f8402e807f0a2a331441b8cb287c3194416d857507c2148c6598063101a148c2968837987605148d4883687c31944313849305b615d409183e1198a1cf628a8c8887c31cf486883e100be2dc45f6c14501292dc63a9875b1dda20a48458c1487c330c41f0806310a11cf604481050a920f8409e815b0c9e32cc0318bec8ca30b6c2ba81230e7a31ec6068c89028a19445b88822981b14b42918cc51803051461d4bef989a0514614473d824615d42478c1900a6014431382db17de1cf462a90550a46316239ec12305b6322439e875516e33ccc612480d8a46331239ec21b0131194682a83e18b7616f48d98f5a85b715d409182db0e7a01540288053101a2dc41f0852d0ca2189c3418bef904620a47998f570eb6126c04c8bef181a468a328cc9d18a218a466f864f0cfe208c7ab8e55199d0f8602a8b7100a601442478c8907c232746288c370c52017c04a87550eb63d5c41482890cfe0ea4328864f19c2338c6008cde87c301545b88f3d04721fb4799875d1046025404c908500be018410686511856310c1f08fd4981b06541444c018d2a1b1431f8f9296e332240a88147198230cc2968ccb0c9e42146098822901b1cf400a8575101a04f40a881470a9230ca406c1230e7a014416d880d012a0264031821b18952036091873d00a6014402a801b05b615d43ad8829101a2dc40318c0096e31d6c41487551e66123c6448caf182a312c34a866d15ba421465c86510c7e32ec362861e901b327457a8c968e7b0b6c2ba848f0246322411d823d1832145c4068b71183e02543aa87531e663bb46068f3d193a32bc13a8837006201fc39e4c1f847608f402e8063006209d464b4b7182460b6c4068575091e306460f8b70901b322411b823d027a0544081880d1e52303260fcc890a2e1d543ad8f3310523cf486e8cae96e30254408c06318ed0b6e2ba848f024602246448033007600e460c851705b632722bac12319122dc42ba8811181300ec28b8c8097fb203c6444811991208dc11e8bfd183e204409e85150206309417b831d0fda30247024811983e46744084c25987a203a60fc151183e1d548ec4c1f9e66307c79e8c80983f145c6444bfd9912005402a805301e62ff47998c3d19b2203c64e815121452ff65fe87f120c2320a5fec23d04720194031805f196230e41a3813a8aeb3224661806517fa15d404a875518273ccc606c5150a2e331479e8cc0901b322417b831d101a32625fec065191215d409e8c89046e08f45fe85150206145c66282f7063a330479e8c990fda30263a6880c97fb015466091af0ca63c6a5b8c123191221b62dd85150a5d2046644851519cd203e28a851719b51cf628b8c368aeb00ec28b8cc085b70b7c7c24123991202ac059805d0aea0b6c03e8123212e1cf46098cb1196e00d47fb809519661d6c414851118291cf605582db00fa048c6448575212e1cf403d805d016619544078035181a3e4460b480f8caa02ac02e80b3012a1d4c776908b101e0cbc7c18cc2901f19540598f8319d51cf6055805d0166331c60f8cb519ee00d45b8412385b6149c05582db00fa15d40598811024633a460f8cb5006a402a091c57505b620440918c89015601ec03e80b30e7a194c7c18035101e19ae3358fbc8e7b15d4055805d01661cf2091c0ab00fa048c059808905be274a408cbfd19da136c673480f983e)))) (q (q (q (ReplayFast.packedGroup 6 0x28403b8075013e02741a4858f1626216c2a040059096322411d8237047a048c26380050156145408188370a2e0bdc2ba80b304ee00c424783470d8a0b3405388708167212c11e8237000a02ac08182f71912145c41b8123098e08e40598fa90a920cac39e849707c102ce00280ab1096322441b8123098e145c2ba823d046e040c17b8515083a08ec20b8349014e02cc586887510ee00c2059c123098e322442580050156145441b8517047a08dc08182f70aea029c11d85eb091e222401840a78652125c14140058246131c4258c890b7616f403c8077014e029403980750b1e168c059815b106e145c2f580048b47105c20e8349047227344cf89bd13a2073c2a0c82518c1048e644841d0b76105c2de8541015602cc03c807700e601d41a4858f0246168c4438cc719863184408857f13f9221e2a080ab0166105c03b841d00e60d242d1812300f216ec2de80750b1e322411c8be9102220944e780a31bb9209662f832d185520465fb851109d219422d1c0790b7616f403a858f13be27344f180a30b462682091c541015601e464482f900f2048a2a0c84b191216ec2de8515106e145c2a08c5700f201dc03980750b1e00142f58bf70cc646522f5c23d046e040c17b8c89106e15d424b88108a8332244258517106e14542a085eb01820d1c2478c1905b10d1e644823d046e040c17b883717ee15d41a38ca119ba125e31a84968bd7322428a8eee8a83212c644823d046e040c3548515110e150417c91d48a8332244258515106e145c11e823702061aa444390b9047610442dd8417083616f411c80bf041a17ac01885410e1a1c2c2b783bb0b1a0f940e1820b044d1506208841708f6320c63d8c850a8213444ae45eb8bd6104420b847b190631ec642854109a225622f5cc89046e145c41b823b082216ec20b841b0b7a08e4386870b0ade0eec2c683e50386082c0568fa9065617ac4aa882518ce319462f8c6f18c6132c8114825904a0f2c1eb8cd6904b32c46578cad1976312c2688824910f212c85c841d0b76105c03c854906922752436c2d901811b162dd8f810d8a14ba425c015009202aa41bc237047a0c74081481199b232bc8288c36868f08dc11e810305ee08ec2dd85bd0472204401883470c4e125c8558e050ca63c94410888d05063ea462e91e30a5d0d1e2dd823919b2327432986290cfe2234410832918ba3ea465783470a5d204611c8277015a3ea4195873d0c52125c1f0ccd907c232ba39ec5bb0b7a42ac64b83e180e20f8224bc047092d15d664c8cc1008e15d232fc071109519468158cc48bd732cc7028cf319a631a46738cf10cba375a194ccdb029230da141ce05029230ba0e2c0470c6a3d9a091c5bb00e614da08acc89022a048c49b85112361056e28a80b28247056c0918c89083a16ec20b848f18320714055807f069220dc29a848f02b6306464481150a220a0c2728cae8507048c63d8115091e056c60c81c5016602ac03f8c89082e10741a488370a220a0c2728cdf239e24aa0e2c1151912145c247815b183231ec044841d0476105c11e81c50a4a01fc29689cb110e00c41a5832f04ea0b5c47f41c59912123c0ad8c190246199c20e841706923ef42dd873d0a69045663d815b0246107420b8115038a123c60c84f70a4a0d2429190d11719045608a81c5838a320a08ac11518f6056c644848f1832145c194865f0a9204f44088c81091e306411e823b006209d4328803b012a1d4c7768fe90a5a17aa32fc48f02b6306432f806300be30c232fc417091e056c60c841d069231ec32f823d04760ca401881150246322428b89d7186e32bc196886d1251275e13a8c890a2e123c0ad8c1918f600ec04a87550ea63ccc7768651203a126458690e490db1a3c47f4329822a048c6448517091e056c60c8c7b083a105c02e808300fe197c1a4883721a221b401d80950eaa1d4c7998eed106612642fa82a5065232da436cc65195e337c667865b1f2120de3338fbc8bd732942f58cde903742f43cf4651992e32bc2f5c0390bd504560ad8c7b038a02ac059865100ba00946738c19010601fc08a4651815600940598c7b02b632240918089083a105c40d86510cce306403f834902da277c7de90d08ca302ac02e80b3038a194240dc51b0156017405981c5024613cc328cc1b006a2fd20e2cc89038a00d414186510166307460b821f20b20262328cc8918120712141c5110a2a2d6a0e2cc89038a1454328828290270b1c7c246c5847a08e41a3807d0275197e0a88c008ca3056c0e28c890246198c3288065027a02543aa8f5719121a5425485bb0d7a04ac7c185310bea323417b831d1ece31d2328c237047a3d3215dc0251f3d07166448123057602ac01186370cc6009434a861f083616f45a580230cc6009434a84110e16071215dc065016602543ac8dd10ea63dd477680ab18f6056c64481230c6e107420b8651069e197c33480811f0617d432c8c2318da439c7eb82c7218e0aec1cc8cd5078a084c1fb4651816602ac03e86508cbf12a466490d121d119468058f830cb232da17cc637083a105c34a86630d221af417c8527055a0d2217cc5bb05f21af22bacc89046e08f408182f7063a326431a849789323ca47b342f9826e14c20adc15b18f50b6e40682191fba1e5a0adcc8905b6056c00a886d0155056e644812302b6) (ReplayFast.packedGroup 6 0x1d3c431473f8e7e025a82dc35916dd4156665830a95cf2b9c06e8a86a093115476f8c96a0770fcc712502b863638ca813c2671615408e781846ea0231714808501d83ce4282592cb251655406e2e284272023064c12150038d760afc1a44fff83da44da7fec01d005e06f27fbc45d08f93fbe33786bc99e71bc40e38cf29fbb03ac06b4fdb99ae428236ec4b70a651b3e2ab86fb0dba1b3a678c4570ba633c48aa4f1588ae3c527ebc38b07c53f3602480bc9f8b335c1304fc1896a3ef62ec852e9f73174422b888703b633c27a6c5dd04ca3d347724fab8d1e0b72396c6f10e593e8e0408ffc9f3f01ec06a4f1585d60d2478a81050d623b745ff4f9380ee0afa365c0770d953b7676e91548e8f174c3a34b2594660fcc5924f9188e611c42138f8d943a0fcc55e4c4b9df21a8c6378c4a9f0308ac1648e1298971a8c6258f5b88761cbc89c4c4b9542112c2388c4b0fb12c0e573887716052a86213842515411a8e3728f048d43171412145f78d4617dc3504f558bb227527a8c6e903620efa7a6c1e119ad3c9628f8c632131130635d8031199e130278fc2f30d353c6e3ed916c9ddf03746a84e9585260ee2740c293077d38ae34e8717061a378e13e83ba98971ea43bc843b18de2dbc56d8de101ba1bbc0d88c4a977f2d5c43b8bbe9bc32dbc43b8be49bbb10ec5a380dd10ee09045c881890dde312e39283bf0d3a312a6ebc6ef189937360d683b89b8711ac44284271541358e039807b044933ee347871499f30bc420f4c6998d2219267bc4b50a6533ce4ae8cf19dba095a676c95d2206095a675c77906ba3392674c1b1071a3362673c27d077d33963ec847099c709ec6534ce1a2aa3d445ff42ef85de107a64bc5d3192d337e0f3908299bb01cc0604cb999722e6266dc101049d33660f0912899af04d47dc4cd58aa23f32669c45304b1333e09b905a996304cc65841b383660c4a633c10f08a6319a665c7ab0ef9332604082bc998f06840d98030998b3c0c2384cc383d204e2660cee108e132ee77082589973043c5854cb786b62e6265ac3bd0776471c20f4cb38832103c1dd4cb1825a00c2367c38f0d9d32be1dd83bd00ae0a6a656cb5707e62902655c9971336187a653c38d00612c3e1ae8b0e994b0d2c64d834e82373c2c08d841e994728743a38a86994311242228af6993f0d6c1ae8b46993b014c7404c9b80fa0afa64cc38f083d325e0878258991b24743a34c89849a145471542b980ee0ae2641c49f0a3131be1ae8b6e98db06dc1274c6b85de1a6a634c7df08dd319e2e8825898cb150c3e34c638a861472192c43d02020c92630c43d02023c2262fc461083d31660e3822698af014c6e14c5588724432628c1db0ba2095a325c1b10aed1286250864a989b127c2bb432386460c9c175837c989709f418746fd8dfa1c0430f4c4987020ef2621c4b50b25077603681dc9883010c86541238a06048a601c06918050a8e03182a2987f19547f74c3d80c6422261dc4d9234130e601f8c3e986f138c86c4c33808e378a618c06b207530be3298f2498570b1c7d1468589be1a12266c4cd1ac530a600b8fc4937b1ba44de415b93c6056a059c633016530961ad8f1e8bc300e42f04c2380ca328a60fc55922e1307621a915a983717448c94671828219c260cc5d32225305e21c9122863710fc18d4c1588564442005c035001520f6277883c9827010c8664c0d8c76406a604c03f203930060238de097fb01a47ff417d846a05f24aec5d312b9221e22888868d8b10ec36242f980f20be25fbc04720392fbe1658f8c97d301c48744b7186d2449a5adc66720212d2e272900295bb011456e4b1580ea43da589c65906621a4c35b4b0d8866092a09cc5dd02710f8632183e093c7123c60c49df80b637324ebc2d321e927560428fda93a3016c7e049cf846e110439286ab0d4a16fc2ab861e9397115c76f88591395273622e91809397174c4ae82570de2071c2c849bd87163eaa4aec4570e5124de21d81b10dde0ef2495c2ab1f6d221e2e79106910b10941ae846a90ef17148bc42698ba63b7c42c8257079e1ca209cc463027209a2438d0af0a35216e07b916e909707f485d48378872092a412c5d1039e095a408c5dd0f4b04a4772473d88be43fa38fc1e908c20f8a362c6e50e3d194621a845d22b517ae1a5834f01a2446a2a0c5410a69168e02c8fbf225915d639785498d5e1c8a2a0cfa900fe14ba20ec0770592030218cc04d059e0c621f0c053063a0a7a1a3c63f236d0ca601c862910a90be627c8c4e854f3ccc7ab87a4850742442ec863b1ec616520adc63b09e602142538e7f1fa5048e33482cd0d21045603a817f0442081a059c3a90511029e24f850e814341cc152409f8a8614c202ec3cb054d001608a8bf1000a01740398f8080bb322400280a1024601dc04f807500f204f402e8511014d01762dd85bd0b1e105c20e8349191202cc28b805d19ce1944634857f1629017602e84c7191213442748c39183632c467480cb05f2300c67541238156145428b8c8509ba3202059c0b319ce137466c40b38996134466d40a79902132c64140a1800a212c644823b0b7608f405080ab0a2a029c4428c7b185a105c13b918d12520cb463b40a7909608ec2dd823d0172221420b8277231a23fc63b8c2d065a31ea050c41d0b76105c2de823900f2)) (q (ReplayFast.packedGroup 6 0x1f642388bd88e9f2b6c5cc80dd046204f41bd8c9f05ca11543a78bff11721eb46b54bff88aa0b9406e8231085209045e187d917fe16c61d1839d0b620c2a5ffc455110a2f6245cc0dd046210a400f813d0efa1de43d587d906220c2c34e871d0dc622e45ff8199074622145e84bff8f5a371245cc0511df640123d6c42911711d3e17280dd0852327c39187210d3a0c443d6874f0dc637825e1c42d04621de43d4874504822d861cf830a96af0aac7874b2580e240dc5f44af18d1e0b7a550caa10e792b9e57883ef15ed2a8620c892a92cf354c6d580511e9d254e1c8892a92a31ddc3bd87cb0f7a454a45cc7770efa1f2c3d5885f880e0e6c185478788a21bdc42f888687b73b7c42c8ced08320f6a376c1f11cf91b6621585c50332090a369c44508dd0f6e22b8ce0855b113c628429583b617441ed878704ad034e79183ac803f10ec15680d3003e117c1c58237200e3c2c77c8c550da60aac1f286e507760a5438186fd131622e42ce89808da71a8c00f838b0dca43d2156c0d3003e117c1c5843b055a2d0449582ab07ca1b941de83bb04ea0a541498d8321ba1a9437e82af892212342b742ad827a1a8c069843b003e0e2c22f82ad16823c5c4958dcd189607b40f1896912ce1b4c0188c0f19f10ab6156810321d208f462942ad80a601441dc401f81a6099c372843b0e421cbc15786a321fe31bc1568f19003e10ec069813d1aa62c947128ae708ae1b4c6e187d71dbe21645ff9155020a04fc3588d13059e0b2465983bb08260d4a369cb6101ba2b1a157c43b0e421cbc392869d0d4643fc63782ad1e32007c65682af154232847c68f910db203743ec830f0ef209f488f8240855f1a8c87f801f195a0ab478c8afb158e2edc22b80dd04d23ee4607877717aa21dc85542ad855e45940d081fb21fe007c21d80d30d461b948bb87250e5e31bc07686ab0d4a14541568ca10da62d5c4a8895314c62bdc5c5803109821f5c15d8edf0d9e20945e146d3855a0abc37286a321fe45dc637872f003e1bb423987d71dbe2c2c00f874714fd0ab621d82af0dca1c9435286ab01da45940d081fb18aa1b4c87f801f01a625a44b390b100621b3c15682bb1e361a2437f84bd0ced1bb66508cad07e62e2c8658a28855f04f435190ed0da6036487f801f0876034c37287250e4232d437686ab0d4a1cbc0818fbb18de00a411e8e811932187c1578f1b06a53a0634e841308860eec13e86d9061e3cd236cc7a70f523b7c3ec8f9115f629b43a38bb68da704f4351801f21fe2c3c59243fb8876456a00fc01f21fe312c57d8bb70d46312c5b08ef9158e0374106843b07321b946ad8d5307f61f1441f85f910ee3a043bb45f98db217e43694e81889e09a43978720803f43fc6258afb176e007c6258967027a3be435190ed0876034c37287210e4a3a0439786ab0a2a3eec7dc8bd50d9e176478d8534803f3be409e86a301a61b9465a90f506fe104c00f50ff81a643e622d8c1c98a733e462950f7884a0c32284c0730a1143d621d8ce70e493e261de80570775314e6298f88a1db00ac00e8102a1d31bb4081823d083d37361498dcca1cb174c22b8256a1bb10ec3778724a1b3402443b50d188ae09a220ec0490839433622b8bfe964b2c941bf8e24a19709a43eb50c788de3b843a350c38bb23bf2860c5150a6542f617880ed01ad31be6378bd8961f2c3c59550a38d6204141a65097893e15c2634cc690e55420617880d6a00709e413b834a9e371ae435d861e9d2b154424f856e9bc707e40f9803087ab11442e9895d07aa095a65ac05100a60efa376c41905e2040c0288e94869f400c1a7401f9f76040c00f82f120061bb25a3cf1b171506ce21c81b295db39fc5f3476f8ab216fa069c6a3217a327c576876f21461cbc21c813d0dca1c941bd8b471df2315478c8e2518f203640698cb508aa32b41728bd9084a2e2c6f187d8995b32b45b04cb58716118465a503b9db62e2a5a3c76f08721b94392869d027a42f435190a306f6327c576872f046e2d1c5c28c4b089610945c58a4d0fb21ea4840903b16f542061c5908095db04f43b790bd1e3203643518c9f21461cbc21c8aed08aa425c172837b17b21b942128b8b0fb231e46f14b8b884a11c2576c76f217a1a8c64f90a30e5e2d1c5768b8508ae312c2128471149a1f5c62a8edf10b22e445ff882522aa04145ca86b122f612d42d48b8aa17b1cdc85150bb85420f8a858ca6d17a216745ea50558dd241527c4d0b11f120ee223bc4771af933b62e984571dbe216467650b18772191c1de50af88c20f92840c461210142ae73f8bd0a14b020c1034c5f8716317a6f1c7a91bc61d12847cddd192d327e64f908f1709428e3b7909f8dca45da84ec18922c942061dd841f04fa0b8c1865055836e3b8a6eec78b0811339e1dd8643195d1dbe56d843b0dca1a8c118908b1bba423c84b842d01ba0b94673905507021c9434e83110f564204223876ea12f1a8c5b7508f86b60d645b04ddda1161a8c5c28427193e42243978ddd0fb2112c238508b8e6e422621d91389bbb1a8c5a3842d0ef21ea46ee4ccb99960c42842c2a107c93a060d68e80a10701ec1004ce7885a1ddc3d3824119ce0c2a82ac42d07760ef413e818920a9378e1c08de30615415682a824099cf0624673508187020e2c3e5844d176d209e2ee8826a0f3) (ReplayFast.packedGroup 6 0x336a587c455192d1a360c8868c87b7117c1ed410b82162d0256fd15d08f9034e1c180d2932f10d48a242d988460eb2085cadf003e0b644cb810b05b22b7c2338bc7161e15246374b0f803e2ecc1c1842322ee1b442258b0e972b17644e5470181fa092216cc2d90216117c11b84411e16266c3804b5783f632c216ccadf003e0b644cb810b22ee1b4416c8adf196e112c00f8bb3178e108c1c18b0f88d61f643dd909d0759265e5ff8bb285b32b7c233810b027a2c3c8bb86db0dc245044cd899705b21a9c65586fd16350b664cb91770dc2110400f82d90bd92cae37d85570b192c9666b901d00612bb617284290e892b7e56f8aed17b11c0622085ed0e022c6e3448712961f0c6c1bd4aed82163e942208b91229e2bb2159c68901460acc16e4afb87e20eb2576c01f17662f1c1c1801f16de2e6465c8bb3161610a41728455219a08cc6ee4ae7a2ca07ec0e04adf82162a3c5ec42d98d120ac416f82d9009a0a7a569c68905b12a3e2208ff6950f117c15584570ba624ac67983e4861b1ea43a283a1061928a6381870e907710fc20f40d38856034c36c47878052008c09d42e3880e0e0485d833882172d04171810b0f0e20ec00f8bb30aea28a45ec8bff15b6112c211846f0fb21de436c8c7f15d928a64858b0a92cf115c863490b86c20aac22f8f14920f112c634487790ee053c0a88d0291733fe416b48779ade052c69c483b84ce0b8a053c68f014d0b8e1718b408aeb10fc2ba42e395b6314408582e310762e623c3c787021520ee215843f08aa1e1c41d835b1616325c76f87d70aea11c241dcafb192e1e143bc86d90e962f423c3c36d22491d3e79283268d1b065456942e397320b8c08587870d1a1d3a3c3c10b0a9310fc2a4474f97b2007c5d9872f08aa108c23887d90ef22b6c36c8be50e971b8c782474787ea408c60a46b784ea09dc16c468d996e2f62171c2e31681034e0cc80d285c7042c1b6845d1e2107460e8878684d30e441f3410b96de1d3c00f8bc30d1a1cbc0858a8f15662b1c214835d172a2a1c22484710fae3b7c42c8a870892174c4ae90cd22aa095c37881050d62071c5ab8abd07de328c1eb8f811c49042e346872f17861d3c00f842d01ba09a44858b1b120e2c3c5958b9515be112423887d70fb23b7c3bc88b922f2090417482e70b6606340cb825902161d2c41d8859065625748aa86570d6d09a63468bc305c62e5413480dd085a1cbc1ae8ca108e21f643bc8241031245e42d987d710b23b7c00f8a290e8e2b9c63d8e248e8f316412b4269976e1cbc57d8fb917aa174c00f842d01ba1d1c227896704d21ddc43b824117a22c0e0c48a778dc63b8a4b3c0dd003e31fc6a98e7f14ee43645e845b1890e2c92171cb950e9e1a345e185b118de117c15580dd085a1cbc628896719322c0c22484710fae1f6445c82e318952c0e63780dd085a1cbc22584710fae1f6442c877922f2090458185b303120e9c3718c7b1c5d326606e8c511932259a63dc72f160644d437186f1045a0b543884c51803e2eca2d8cbc3172a1d3c3468afb003e2e7c637845f05560374216872f027a115c62885b105c6312c3bb887704822f440c483a707461b8c70589d10aed31465cf872f18a206240cc8bd10dc638f42bb83a913a237fa628cd5308be09046d5877700a221646768fbb22aa10646284c4b9dbe21648669155020a3142346cb410d1a2b6a5dfc4d90cc2215a346c68d17862efc5ca8c4b18de007c5d98bff1c49312e06e8c6f18f63544216801f15f62e7c5db8a290ba6389453b87850ef221dc1208bd1074e1b8c7174bbf8d1a2f0c5ca835514520374216801f17b22efc64c83ef17652efe1aa801f1736312c3ec8779048232b45df4a77889e095c15681c717aa176473f85bf044e156402881c294530374216801f0e8e2ecc06e842d18961f5c3ec8edf0ef221dc1208189032228a45318a77055a1b8c7718a7a8e8f2bec5cf8bb714da1d1c0c88cb30f0932d61d28e0499671de41204c4b8896370c5ffc3ef178d16c606e82310b611a365e18c4b003e2ecc09e80dd003e31bc7128d510d1a36a41d383a31c5e2ffc6fe471d8dc61c3a346d0ed00a2040c013802903861b8c526871d0d1a1c3c35286fc9897007c5d98bc3172a312c3a74c518d620d4a625cc5101ba10b464c8bd91616266c4cb844b0ba6312c0e382570f0a1de41208de1074e0e8c3718a4d05a2382a656c189149a0b541164c4b989624aa64cc0dd085a2f64585844b0ba622143eb87d91dbe1de412b824118a7071c0c4822698a303744b3c01f027a259c5ec83f514fd259e4b3819114fd24c63688930989745ac20687018e0217b25e1c73717852ffe3238053053d2bb65858bc717ca3ee457643af84fa0eba5e1c74f086a2e445a04b9584ce1d3a5c8c45b1e551d3e3a78b6e970b1aac370871c8bdb1c8c39086a50d5617b25bdc45908f51d3e5bd874f15b52dee82d8b988e9f007c5d98b9905ca1d3c22a88b90f0a325c585474f8e9e2dba526c6e30e291eb6371871c8b631eb42d849318d3a1c7245cc0dd178516c606e842d046216c4120474f803e2ecc3288adb0e9e1cbc2148c9f0472037445c8b85125e24c422584710fae1f6442c87790bba21dc1208b91031206443718ee30b7e29345ca8555110e15dc5bd84a508c207a47e248b981ba10a417284551786))) (q (q (ReplayFast.packedGroup 6 0xcc1368cf5195213ac1698c0684db1c2c3848015083600cc263858b0c023b1483d8665042e09b42758e0521320b442ae8eb30d9a0e9c6e4856b0b12131403f85bf0a52367476481450546196c001886e84db0a0c3858709002a106c01984c70b1618040368ec520f640dc3328d391a42016c84c82d10aba34943668399074e0a7c68582f70ad609b42c4c5891f7d09b614184c500fe16fc2948d071a76052413646cd87960fdc3e186cd1dda206220dcecb19fa13ac1418d3c806741ec3858015098e162c30083cb206e0e94319841b08220a0c01984a70aba1b3410b83f68d9b1f143e1883f1dda4012300cdf718e213ac1418d0c883719943849037098e3b14150827d20f6106c1e5860088370a4c1df8dcd07763cd4253856b08361b342df85890e09180683d84c7206e1c2c300909100664514253469ba17608a452d4601a0f60e943818b9c806700cc02c90bb21e1005661386010a4a131c2c585131d8a41ec38486650e16005467e8c71188a085c34d815b197a310460382d500f202aa620c3cb006a0a8c8788ccd19de32a234dcc71042e33f42de829300b2013c1148c5b0ae6405a00ac4c70c021484332869b002a1614262469b82b61a6a613c6010a4a131c2c585131d8a41ec384870b1ae6309c6a58d410506085c0338d031ae235a404582cb02b6359c6b68059028a31046a34d718a261c2c83d84c70c02162c6a58217184e1c246b982a107961a6c019805b21e2359a34dc5210b1640dc3848665094e14447df8ee31eda008c291869a8c03144c76284c720f640dc384870b2196013c16982d50a22129c2ae8f971ae6359c6b68d71074a18cc181860105093e5e8658ec505a61c2c7cb803f1c1d3e5e81b84c72196013c253870b0e1241ec86c8e790aba3e5a86ccec505a61c2c70750cba1961c2c26c8e5ca1971c2c68f50c797fa30843b1879e9b9f373c80046018f261e5441788430daa180434f4ec5898e40dc33286909a6f34dc26c84eb1d8934de69c84d11a6d42ee10f821d1a152ffe5ff8ec509ba3af26e5c3a3074a372a75fcebf1a5e137469c4ebf89d6139475f50ab89961364697505b8996393a5ffc4a909a2416a34dc5731dc616e42a98bff0d36106420a83e30e0942763818200a0a700d48294c9d85a23272841c0390129420610a857f0b59327618b8c9ca087140c8214f9b8cc23e6a83dc70b1c8141e602091bd2041416e75f84cb1d893ae675c8ec31d2e37cc751821707960e941fb50058daa17f47484f97874a40148124eab9f2e0a22754ceab0abe3aa2662ccc51da940de3858b84a03b29e453f90078b4a29d2145c28b093934a6694821f09ca3ae2694cd2f1a52132c10b8d370b163432802cf970bf13a6e74d84cb1d2d400e804825683a30e0c0e84ff9871644727fbc73722ad37863728de088db0fbc23649978e6e265a7ebc6870a093eee352869a8dd71aac37587249f2310ac1214f8d80fa465a4fec9fd0a65375e0d88dd6987700e461d4c29846e30a220ec161083933660cf8cd8937b10e44de40b3808602ca7c0c42b23153c7e09890808d731ae478f4f7b807238123b4c0710ed1063e242818e8bd7400c2f54f798ba645f2591c1c716451b0e03d86c29e9f193c83d4ef7890a3bda449c8ef0b42224a534ca691792169c5334a698b5616945344b7788a22dda791c4271e45329e2168ca70f093cd67b5858b1fad3cae21682449e531de46e24975a0f23b524b9c97d12ea16644b9497d8b3e16944be4f23a046091254cc19d15313c5622488249e2311247bc4efb96ee3ee45c14cd3821e334a6b7c5d90b1d34fe04184c498d317343bb87791dbe205c12c81490bcd2b966348ae51a0a052c69f49fd9b2e13124d5c9ab134e16844fe4d119ade3442774c5cb0e813a2621387409d0310b41214de188761c926e6c41308160eea190c275064126ae2d589aa98db10e4636479b8aaa1e6a62fc23918bd344668889a6863b0c748ba4cc7998e11d26e2c42704890c8613c83209b87426428d4d6f8b5616944d444cd80ca13324d5c59f1355001634e8004953315646b74a939b862a641ad8a929b870d741ac8aa485270a4c02c83be979f370c53485a1179d370e2d3859914d51b7e21d86df0e4935f621c8ce3077a0eec13a8cc695d709d413b82dc90eb09d457548739afa21d41ab88729afb0d741ad891081e703cc018479b871a1e6a6b7c38d1d11005e00b80150275329e3bc824495d709dc16b4ae5828a050467f49c580f20134060405d80da01724dfc9bf13892b8e21c82371e16329c20f49c595ca2bac1ac89c4938303dc12649bf93822b8c1ad89be93830d5c1ae89c08f07173422485e70f0609626b5c91d04b134462d389fa99f31b6480482ac99e704a48c14ce1804200540e1425388a608cc1294cb988c220424a8c2310332254436c47bf88a620921ecc3d916811e962ee845d0f490f6665c80c684a73b7c3df87cb04a60ccc1ec4cdb855644c265cc10b06e6281a659c38315d932b60f682b507d1328e794880c85b700ec16d4bd18f0e2f4430f46438c860a7a650c0811e9132664e8829f0c86146264bc039177d3146628908298f703ec637c1a7049d31a66a88d11027e35f2628c027004204ea5ffcefd1ef52f4615d802b02750a56227829496af45940cd8b5723091c060d3870097873ba44434bb7887a) (ReplayFast.packedGroup 6 0x58c4464d419e2a3b848cf4d3d917e26262d389889a77170c213826c9a6b170c2e088ce9a671de48084d31951e00940159141228e04ec30b8611091e1af48608f18995f11840f48ff28c971ba43254bfb835616225fcc0f70a352c36017801d091a12440e186e30add262e80486d892fb0e2c34849698dca32ba4b1c45d07f5202e07b824e8d231b9421d83bc8bd3151c28c4589891a12442b84585846e3bf22a2cf0304850a3614683be8a43393c2b08db8869f172c2c4431f85a60a720b1c8f9021e24e2055c0ab12c6161440586110c1634cc821906a81572fec24784911ade161400e880b098e258c30b8611091e00940158ca30bb21c0c18f80c1017e273411080ab06ce1af409d85368157258c0b180ab09ae132c24680c70e0e1c2c7608dc70ac6262218fc6170c22123c017802502ce057c3d2853704021af405a845b2212103c1a7416392c6202c263802f004a00740b180bf063e1e9484e8ca2863f123c2488d6e82c7202c247848d092215c41108d6e815716142908545015610c4305898b0c22131c2c281630d22202c16990430a2a0c7a0b1c96312d202ae0b1898b1016161430586112086009405586170c22182c30d906b1956167c2d28bf882c716144c5860b101618448218521098e009400e802b02c6040c05f8545046e2c3406385e912f925a62c2898b0c16202c30890431a62258c218910e92c71614290854592c615144b44d319316182c4058611098e0b4c34849638a4216944c08962863f11e420a831e8a4334ec26b8d351a621cbc24685211c8d34ee2468d35091e390a4bed0c312f934d6698872f0996138c24785211ca534c6698848f091a416c72e4d318b0a202c2478d311c6e12342658e349a6311a46988d339a66262e247898b09c6394a699c48d0996135c7234d318c22182c24690431a62132c7134d31891e38a22c2c585091e132c26e8e508b0b123c24685851c8934b6327869a9a571cc44b74bfb930225f2405c80b09b234aa4c5c48f091a390a4c0c6e3055d01b6023806c901726045fd880b091e132c2718d330e121b8c651897c9303123c5fd84cb1a6a1234248856f17f6157c4c4497d92fa262c2cd89809947123c2488d9497f7123468a4bf9932639fc4c4480b97f6132c26c848d19462fe44054bfb9946123c6958bfb101534ae246848f09ca390a405c5e90be11e864248e3e8cbb118c77245e9892217a42df458589a2390a290c4c70c22182c24785210cba3974348870d002a396472d8e370d7e139468b82d31c060e942c2465d8996148626386110c16123c2468e4f1c861a4438680151c96393471a86bf0cba136468a82cd1c2a01c41e690670f42202c2904ca39946123c2468d311a5613446964d3189ba132c6984ca389ca328a69cc27104e61d1269bc48f091a1a3c05d850a9a5f112c2374d29932616644c44ca3891e123427584d91d751276022863519461272692c3eb09be3c722c2c633008e3aac2c24d23827e0242690c05f028e13b404a4d0d80c23432608c06500723042686c0390426025a685c6ef1ff1341e31690b68aff17946c7457d8afa37542c08e5a8afb15fc2be8dda9a07340c6d6855f1b69340e2b185611c951806317860099fb03e44ef4cf5999a397c26b8e50999b13a42688e52997b140431d881e995318a46174c7180b6278c1d94c5b80ea3e1a622c4f902ce2712620c06b20c1201e10b8806984f0f142bc8114984720847ba8c078ca6308a5ffc065006e086404b4bfda01e2b7204dc071013520ae415905690ef018410984e690df29cc04c4855a06a025a41fc7f720c1201683a837a8f8b188c42a47c380b6368a36ac035029a0252273c4e721351a7e7f58bea8d37188c33e46938dfe16322d6c21d0b5918ae31586658abe1252300c3031ecd0286034832d014117f603b804d058a03022c4c731226916162af86310da914862be865d0df1106e3318690874f1a4c184869e81431954050429380963f8a145ce7f13a9094e2248423070611ac12987d684db11242e68740811710ec89d406d8c6a0a2a019c0750096201200ac70b1d8a00cc00a82cd1c45005600a84c70e1634a4762870b0e1241ec2638015006642ac75f806d09ca347a036cec31d4634bc75e808b0596149474b8eb11b3600e48778791204900ce38580151c9e1c2c26384cb0066162c72e40338e163b14272803300da0b4c68f40338e161c2483d8ec5002a00cc26584e505423b1c7658df91a7a14941e582d52122367c75a85230e060cb41a68b7c80db1c2c83d80150996157c0368e9b1bea0e94136406d8e161c2483d8ec5002a00cc2af863109ca01b402383a5204a09b43c787951bee343477688430a4a0b5436a8d771be217f45fe406d8e161c2483d8ec5002a00cc6548e051a4214842c290908067131c29c8ebf17fe0b4c16690910b1615e401984dd1d863a5c75c8df30f860f2c03682170ee23e84878403389ba3a8a00acec520f61c24385801500660e9c26384d109d6162420d86010b160a4a300c2d3058e348a2c4cd37059a3a92149c293059a32f4141429389d6348c690815b074a0a4c02c869a874f131c7658ea7059a022c1658d371a723dec7028eb30b16056c10f90250c0201543cb806110ee42fa019c0150e1600cc732426d842e1b32019c70b0066134472e4033802a3b14384870b0836)) (q (ReplayFast.packedGroup 6 0x15162f385a70a8a2f02013c02700422cf266bc0dd199645fa2b4c42701ba33ac79543138dd608e42ee85bf0aa614d42988cd70d2a15a439241b5888206d41894cd78a6a14c434a85188a131104375823712aa150c24f8b7b0a321a9428485dd0b7e154c2aa8cd68a13150c24f85190d4a1f1c07680f716f608dc73f8bc508821bac4aa85090b7245a42d08a648a13150c3e3849f0b7e154c2aa861f0062130425b8541013e198c2844c6198c22f0466f8cdd16b1337e22086af1e0a040463184010a3d33762cc85a5178a2ef42a18fc10d62172c225903b0e5531861aa835b06ba2df45ac86af18c1335e30f8981096e027a2a2c5c3157e11042d08bc50a8a4512668c7310b05333e17580eb0262035a2a2c5510e6a1b8c5e3856f0b56127c5de408d884e15140464cc78ae647442b74cb19dbe3b4a653c26716f91976270865c908f00e40318cd120cd1be681286bf0f1e211c37c4ca5879e0f2c74f4ca39bde0f346f540b181620294018449b8e0607c42c940418082126a634c03b09c2018c8e14c45860a038a068c0d100a20072618c4e5210d306e772840b04992fee33189fe97db017c5f64bf9a0ae3e3c87746958d2a19b430f4bd180be00d46914bbf9cc636340a38d1c96f7128c07e851a83db078c0f680f2803b00747734b57803a331a59ec01d1af91b7e00e86de967300746714ae3803a2b8a59bc01d1bc52c9600e8b24961b007466f4adf803a3f6a2f6c01d0bd928ce00e8b56939f007478d499b803a3f124c9c01d1e99262600e8cce9303007466b44c1803a13024b9c01d1961046e00e811a8bd700742f5496f803a46da1a3c01d068d259e00e89ce8dfb007437e41f5803a07d24abc01d1e8124e600e8f42923f007483b40e7803a039a361c01d0d850bb600e82ec8c3f007430f4031803a00c247cc65500c618a401c88f920ce247c04b83f11b26435248fc6291f5d23e632a862920e5235e03190df0b45057e0af8cdc8b2b01e427a84c51cfe1652467c1471f0522d602b8dde84bb020412e83df1e8d0ece16183b290df054443748b1859e311218fc04d063d22464488d1709963452448c4e509b2390a446c17f0442012c15341198292046234dc64f1eb21a6a441c3ef0da51fae10f8bbe8dab0fcc4b3465d98123e2c36a461185923cc22d1c063210516261d08aed0fb114863298b32891f0504102448d874a24fa241c449084e170c122877918d2339223cc3f51a810a4e28e85a30a35081618087ea82c7032c61840f3803a03a407940f5803a0a4c01880e5037502ae05580f51672168459b40f58b4e167459e40ab945e28cc2cc8a30805f2f3c858401d8f82266c24187310b9612340b18777102a00742e18427048a179c06c85390a35007644681630fae1f044cd801d0b82260407a8d35110600bc48f85430409007600e888d02c620543e0899b09061cc42e580ab0bce14e446b8bfb1f8234a20b1c48f09061f044cd8859069e1bc476f81631da6071c2c9858113250abe372917482c7058c47c402f8906112c3e0899b0e6200961ae8b8a803b009400e87c11a56266a00ec4790a42007444885a70b12233a00ec01d055e34f200ec6e5005e00744c081c122c91626017801d0b120abc37781ba8a4308fc017801d130206f424689891162340c2cc85210e0e328c45a458388460fd423745758bb61972241c02512dd11e63e0899a82c717740b140f581ea34d20b1c2391df903d62a78bf8811b109c6974025804a058c1b88575011a058c01287c11336170c07a88d6811b11e447c84570f82266c2e68611004a058c1b880ab091e179c04688151dbe216412c825712ba04142418939066245ec4c985831c51184623c802502c60dc421880ab091e14e429785d911f2264c3088fb92266255a308c02502c60dc42bac72f018d058e01285750c2211e439b81628c231844012490f8e6e152223cc45d004a10c423c802506da243a308c3630e6e18424b4c4591fe522fe7108e73066e3632308c02508622dec055861108b60bac5c88ca4804b1f044cd8025132e34f2412c7370d89186e22b88248c2f356470483091cd5009645f8025086a1cdc305cadf018d058e30886170c36182c5e881631b1d22fe45f80250f82266c05586170c22182c247861b1a6e265c3288bd10a6e17644b949238466115c84748bf886a3c5a012c02500571cdc8824025804a44940b281670c1610d478c8c1d082608b44b48b0c804b123c246888d004a00ac05b8506805700944468c1d0e6e34dc8af40259246123428d888d117e00740158103004a223245fc48f015614cc0828fc120de03643e0899b228e22fc4c988f911ae306c2e18ca6804b10d42478025091a1cdc6988b911f9a141a6b4c4332265359e31690789a97049c42544978606125a32ec1270cb9351e225835d168d2fe62468bf892f3111c238458583263312102c48d0202146a055c7c11336185c30886bd01560814220872f0e6225bc22d847c840b1ac430b86110d7a02ac133820489231cdc87d42058f82266c2c285d9040a455447c420591f2218c3c5848d0922115c4c98825117e45a469440ab8c2e184435e80ab12f2123c24684910a86141c6a3812b016e027c2ec82050ae21f04694899a9a8f12346a386af0a31351e24690ed0a3522360558978840b00bc00e848d09223ff410281ba82c7) (q (ReplayFast.packedGroup 6 0x9d46d28db51b560e94116889c8cd70b5c684821f05ae36aa2f9c199111d081e0c888cc840709dc011802d04f6080c85782068b6309dc13a81071c6638947088dfd0e1a1c2c717901f1c6116261ae8920886709dc13d908c877302d443a43b598b2439214ac6f705290d4e13b801b004609d445c86b685af064c0ca88c684a307c440441d58e8a21fa0e0c42b0e8d05560aa83f107de22920aac89d07e624f208dc01b005a09ec13a83bb07721ba40de410784f609d41da86d1020e10ec1dd4107928e0b5c1da86d102361f5409e801b005a09d41cc8107017605540ea82510816245474a81c084a309dc13d870307c9075609e82750faa0ed40aa82d70236041c368801b01760e6413b8023005a09ec2a181d506a60704128849f0ade080c28c85b91f6e0fa4335854086a7006c0148103046e1f040ea82471e16118444941d58052006c081823704ee008c016861d04f6245420583e3040617742df8c4d0ab505566a683a51aa5041e16b813d04ee006c011827b017e1c7c08381f10b1204f4011827704f60b5c00d80bf0e3e055408283b5020e08840f881d508be0f9437882750da2046c13c835305aa1c2c1a58fc90a4e17cc08585e5196a38e21a9c7150e5e30620aac27b04ee0ed416b813d0036008c05f871f020e07c40ea827904ee117c1a986b102360d241b382d705aa0d5413d83e50de2008c30984c5027a006c05f871f01120ed436887d50e2a1cbc54388e711c6333422587270ed605520eac275027a1e1c21981d5021e162647388ef0b3e1f0447941d5925224b42cf87c1125d041e13b827b05ae04f400d8023017e1c7c1da861304d609d41f18fb708b21e1c2198589021e041c488892710120d74262892d0e660e9413f8e131ba638dc0ea85b08e6709d4399458984ea0ed409e827704f63edc1f184590886236c47188dd137e16241d2873386f637f22c4cdff18fa162444244339afe0e946bc42d7876a046c3ea813d04ea09dc16b82dd0da2006c13d80290d1e10cc1bd832b08be24ac1f2858b0e161ccc8bb81028e6709dc13a8d4d1a9e354c67f8d55043e325a219c277003609ec13a8029078a11641f283e30e16162c87d8433020635346a78d5319fe35541d2821f1b9d0ed608d813d04ee09d41da845908be226408d8733076a116422f813d04ee21cc1f4870911bd21ce47f813d0036008c05f820d078a1f541da846108be102c309827b04ea08840f883b9098a21cc48a8d531a8635546a683a31b9d245600d802908ea040a439c13d0f0e09dc13a8e131bf635ec4398da691ff04f41da845908be046c34788df86f61ada449c89311e522661bd82d690e70e8c43943b58e66046c3ea813d04ee006c13c827b00520f141f283e30fba040c607841f1aa609d46a6801b0e122bac6ab885f1a860ed41108fc690bf0e8c72a821d1ed11f7613d8279046e110420f47338faa04f400d8279004609ec13a80291ab6323c71e8e0b02061ccc59e885f1c5e1f7420f82471b6a0e8c48a835d12791f7613b8e1f08c2117c3c387dd1b15217e09e801b00521f546ad81030e66323c220885f1e1521ce46f810f12491f76439832d124d0dd648a88990322231208dc8fb0faa09e413d88ff181e046c4828459086a107a08dc7d511fe354c607813d0c26183430e827b08ce0d746a8837508be046c78c843b04ea353400d802d12020e941d18d5b0fba350a47fc13d0c26183400d861d04f600a4081823711fe2b8c399837508be110408d4ae39c4a0d746b4890491ff04f400d8029020608dc309860d04f2008c30e827b04ea1ccc482835d18c237f46608ca711fe117c08d8ae3048e24041d18da8994f006c13c8023005211840f48ae3112e0fd448048ff91fe04f46534cc1827a09dc13d83e31f6e118447f8ca78f0e3bac46c4c61803600a40818733120a09dc13d83751f6e318462d916498c308dc6308247087224041fa822d112d318622f8f0a8e6708dc3994b9d886a3c2a48ec0bb1f551f563ea892090cf0c241828dfc90bf117c1bd47d5a27a1f523eec6e303851f5606e88d28e6711642198f0a8bdf23ec06e88c281a70fbc06945d58dde3a2a2a2c2ab1ed5027e2ec84b5013d142648e8256864b1abc192437388920d6c6608cd285e70bcc7dd436d8a8e1472045c08b1e31095609490a08117095457c808b194d0c463588532811703643e08bc701162ee407b8ed913e62d643988d470d3a11042408c6084ab110476c825501ee27ca12ac08b17722d6421287c1178e11241ae873108e21f743ea87c1178e022c5dc87310f822f1c2e6808b17723184284824b177a299429d854483b317542f7408b8e6e2c9c66f8af9086611f422d8b7d018e022c1b9836d13e62d640ec8b9d04aa0364796425588520b9406383552092390449187a710bd076662a8bc10be22f1c77c85a714c9022e66e8bc701161cbc219847d0e5e031c22d8b7d0e5e45047968b9d01b21a741aa831b16b210a417283110f4e3b7c3d78b7d0e5e33745e3831b16b20b941aa8cdf15f2174c22b846722161ccc5e288671dda338c4f9810f04aa0cec19c81d90d6a419a671c373164d33763978cdd13e644145934cdd9e32036439791410d3a337c57c8cdd14ca3be45ce8c1d018e116c1aa831b16fa2d6417290490852434a66ec43319ba169c5e04cdf8e6e2a3a66ec72f2289) (ReplayFast.packedGroup 6 0xa400a83b9000a102c19d816506ce036478c8029002a0ee413a8e0904020cec19983d71916110c1c4433b84ea382401c8015040639d41e88029000a36240ac8d59019a00a400a8d8902b23c641a083d70f5e0804645835505b2110c19d892707130e241b787ca819b0bf406683d391023d9a1c4c01504060ee41eb87af06aa110c205840707fe11c43ec87790712362419d834112690e2613a8e09040639d40148005071205966ac81651cc200e41e884310e4a39ac3868e6709da34848278c3e8713080c73a82751c120f4406c8f1907110f46317863307a639aa199c2fd066623ec1b489108713032c13a8e09007201a41018e7504d611dc3c787950f2e0f44421875b1cce348c43588d30e76406c386838507121b5c7384477850e0a2473583a107a71c5c73843d18caa01a43c787971dda1d6c833906307a60f4426384db1ce637642c58e568863058428b8d1b18d239221ebc0290406080416c83550886102c3eb83d705b200a42188919085a27044654431805227041b743d788e225aa1dcc6190c2609dc1a18e1c86eb0dd44798ed511810dd612c85b30b9a090c468436f884a109c462436785b225aa17fc63518d100561018747002a24320aac3b902a906de00d802d036d0b6639b82d90051080e014872f040625ac16cd1051219080e39780290c32184c306861d04061534655420388ce10c20dbc1c30e65041e4e08029911200163e08005093a0014014896a82070fbc1c182d880530d9c01481031db21622081c0291db2248401487dd08862e2c3eb8edf020e040c78c86190c2606dc1b78341068623d417f8203055a255217fcb8b0fae3b7c47a8ed310b21f64212808b12ba08cc13b827507aa0f5c3a28e191bf60bfc28a8e1a86df1f5c42c8edf04ee17cc47a41b7820e040c01487dd000a1192081c0290fba001409e8463020638cc815837a820700a43ee81b706dd00a60148267000a1f0424e810311a50d4e13c827506a5040e23b83670206120c47a410388ee0d9c09e800506ea09e413a80d901ba040c2bfc4270892173469d8471028632ea23bc00512d5040e46d843f06a500a6469827b04ea00a4081843b22a1040e0028367027a0dd4218896b128e2614213844b03323312014c005027a0dd400d80290dc63c141bd81031aa2037449043678f820d9a0a9c42507c5001600287dd08b624d43e08727000a1f741b3813d08b61e1c30c86130d7a3c6406c827711ea137c08787891af636243b6832f08ee15fc0a943678c32184c306861d195500162d88005224a0d9c09e801b0052040c21a845b1e1617bc607400588b60d8c00245b18f821864309860d0c3a32ac39388f50e4e307449a86190c261af409e878704ee137c08787851af636243bc88d3065e45fc23b85491241158e2138cc4893b1cbc218810a891b10941b9445da3361c8a219c4250b820f8a218c73112d50f8e22587311dd10dd61aa874710fd06de3ee845d08c204f430c861306561af4397861d036e25ac1ad89550b960dd429c853b12ee41bc25a8705131e3b6437b837b1c610dd63ee846112aa110c3a085e7084620744a387df1df23b3c45d41b78fba11744b587dd08ba11042e089850496118437181b702aa16d4221872f06b611cc4aa89470fb23c141c18aed12410dbe231893486a71abc19342078e0e3c12101c2030bb2263a101c5390a6908061b7890c823708c43eb87d90f961de417e8f2a81671f5c76f88590be50056892860d04ee006c011827b04ea00a408d820d07721adc43a868f10fe02cc1cc8f51094e080459e8dcd077e08841f182030ed61c2c83d80151d0e3ad48758eb08407006c0148103119221e47778916840309dc13a870d0e123a847438eaf1d6e3ac41e68635008e3fc2059d12502360ee435b887f0d1e09d410182010312081c38580b2840f21cc38742038e1a38ca100d12502360ee435b887f0d1e09d4100870b20f60054743848d1d690806892811b07721adc43f887504ee36a411083e90ed616c443c411b86a6224c00d802d04ea046c0dd82011c1e38cc6dc8375040e0c04181855d1abe39bc28b8e4f093a3902100c89302361adc1018200816737f47178e311b5218cc35f856307523e640594201a24a0554016801b0376008c13a870d1c4a202421882011b5636846ff8e3d07522272101d125005a006c0dd86190c2609dc13a83c50d6e1c34385843307d2202435e82031b5238b42bc8e251bfa38bc71880430cae1be208dc8930876046a449d16706a5219e4338d4d06063542447c301186522162139023203517ce86690a322a906de13d8275036e0f02218c27704f2118c21842d78b961caa103c2070be622b2103c2d7040e250243fc96b0b122222439d12504ea41ec00a893f12b2372c7838e8682ab055449d894b07ea2282404c93512420d5c4b547d584f609d48a8476b8ed61f546518dec8fab0f5c6528e9c8ed73ab46528dee89bf17346694431824e0d22190c4df18e5001613c827b08620c84002841e8e8f1abc21f83208e6708b439987c10e8e223c2d388d08e8f09dc13a81991a12082445b88970b4a0b7434788a88e671f044a2822d0b4e2272393c23908ba2e722f9c5f3113919ae33587270e66183413b801b04ea0b7434784a70e8e1dac71e85651c691dae1d189468e8f382c2b28e008e6724040cc88c28e4f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x398c289852509fa357472d832f1a3a0b34027815e865f0c04021814b0436019404887551eae304c71f42859b6e055471082851ee238c419783cb1a3a0b3402780c0879702240a884eb043608b44d3432f9b6e0a147b88e310086131c28084f31a3a396c0a8821b186a39cc1078ed113590a167b88e31050a3474166812b1f190a1609e853900860224275821b02e6026428b87551cda3d5c3004155807e38c405f8d1d050a396c2798fd30a4a398c71f84eb02a90a1601f8e31017e3474021820509b23fea102c2191c7d0716330803f1c6202fc68e81c509aa435a0e2c03f1c6201e473480bf1a3a13ac03c8e69007e38c405f8d1d1c7e087c01c8063012e1d543a98f57204a39dc1028db720e213cc0e2420580f239a401f8e311c7e02fc68e803900c6087c04b87591ba21d547ab83a318260a2417b85f510ae0cac40241c598ba396a0aac03f1c6202fc68e803900c6087c04b87531eea3bb464985791f36396c296852b1ce6196c7488f5d1bb502fe039815d05aa358203cc1551aba071468e84e900e600fc718815900aa1954314867f104620847ab8eed18ba396c27a80bf1c7e39547488078838b13b447c8e3e82ab041401f8c9102aa347403184ed029a21f446b41558caa18a403981551cb6134c0e28e3f109236ec6ed8db702fe1da20e2ce5b09a638fc32a88491b7601e20aac04f007e38c40ae80730caa18a427a80bf1c7e13a46dd805d00f336dc1108dda807f324c01f8e5b050a347403c8e4d050639a40aa8d8d0a5a39cc19781c5027a055c1028d5c838b01e472682851a3a00fc72d804f0d6d05561428d1d007e396c64980791c9a0a0c73481551cc60cb482b848f02921e7c6ae87b90a2e0d7c1818e6c82ab0a1468e803f1cb6324c03c8e4d050639a432a862902aa20ac6c6407980f20714731407980f2363401f8e5b0b1601e46c682851a3a00fc72d865b09ba1f946ae804902ae351473484fb07951c9e2968e5a8b1714b473941c580f236340aac03f0a4a396a03cc047007e396c03487271aba01e40a487471cc501e63938d5d065a011c3b58e630d0a39a403c81550f6e07120aac03f1cb60a1468e84fb2122176402483550542324c1818e6d0c6e2fec2df8e3f0aae161c26e869507d20f2c16c858b02a901e601f8e5b050a347427d80790cce04144fe476b8e4e3574034803f1cb61d1e2918e731fd21e747ab86010a2a39b2393c63507730c040a080cb06810a161428e4d09ca0a1472686350072018c01f8e5b077235743938d8d0a4a398c0a88c688e4f0514393473ba15a18046ae86a98a2e39b2142c03900c60a143548d8d065a2fb43aa87531eae3bb430082a51cda17d428b8e991ab91aa601f8e5b0a4a14b473186a91ce51cce2758e62850b13ac1428e628547376c1518e3e8e4f00fc72d86350e4e1804736851518d2398a393c0630f1e1e5c776875b1fd22fb473984e10a46398a142c03f1cb614946c685131aba0a1437bc5231ce50a1632d8e8e807f0a1401f84cb1c9900fe142803f09a2398a01fc66100e20d5413e85110a2639b46ae8867050e00fc863878f1b1a3bb47f485271ce50a1637b82851a391bde01c87271cc61bdc6ae814b20151c9e01c815120151bde2898e4d18ba1f8c5fb4285850a23f473442a79b7e30ba142c2a71aba31743c787e317ee393428085171cda18bc30083031c7e010c1428db7074a41c473b42a78fca39342808de506aa417c73b870d054d1afe3308071111a1e743f89067184e3e6a1e5c3cb0dee01d405f82210d7e38fa37bc6f71cb51c262c9857d16611bde3d08dda87970a8403c80bf1c7e1bdc6ed83e9079627bc3848e730a4614b473181491b191c261aa82a10d620cbc3848b791cc614941a647098fd2396c3548d1d00f2196c09e814f1aba012435b8e4d1a8a39a427d80bf1c7e1bdc6ed8e910f3a1be67998bf68def088435fce071b6d1ade03c835504fa0a84649828309ea21b2354c1510b463e3c8da46178c2e194c5f5884f104236dc7ba85890c571a5c6ed46178c4e0b3c1648e3f1c1a388402e8e071c2e376c6db888d104517ce03d807f0af90a9e71f8e311cf6031c2348bcc82eb11043924009807605d400482a70eaa025a2f7c4e5209916d659b81388b671c0c3764211884e1f5c3ec8edf0ef23b4c1088242880f0d5c2034479884611e22d8c4dd0c550fc6031905283a30fc40e843d388be0f4a2c5c43b0fa90d4e21f83528b13012c62d40278032009a2a6c43b1a1513062698c40893b022c55f431f8c7a0c7a23bc6a918d510c62168950861b10a418642e388060b8a0c7c045031d101e2238b4687ff0a8459143d788722d5a1e9c36919b50f4630984c0877300fc87340ad8a8e39fc056823d047612fc07980310713129428d43678a8e365a19dc6e319a904062208f050d5e04045db90b306450cce2248024860f3224240426b8aee145c12442019ea2277c3254179887e1abc88c40b38166467a0b2d0cd06624552002c6190c2600541a18029002a080c73a820102ca346c0b08d5902ba362406582751c1200fc1dc806907a20f5c6458355000a110c205826b04f60ccc19d87171ce20d04183836708e21f2c3ec84770d820e843bc87930f2a1e5c3b1884301c21b5c2e28243031205e41e088690e910d0601f83d2867709d430b892082cb080c73a82751c12) (ReplayFast.packedGroup 6 0x357441188291eae1d6c1448d0d0732376c0bf90c480ff19144b785291de501ce33c8043806e41c438840379c7e01fc72d80731cd2010c68e84ef006e38c46db80991c1a23e46dd885f1c42193c1e28e73067e3cea04cc0731cd2010c68e807f1cb613bc01b8e311b6e324c1d98e2114e620f203fcdb7008634740398e6909de019471f906517fd010e0218e0d0132396c0398e690ca601fc6db8dbb1c7d02660218e0d00fe00dc71880731cd236dc04c82c91c4236f471f4099808638346db80731cd201fc27a8c931c7e0e8c6dd8b190c9a1c44373859480ff01cc7348db709ae13a472d8e630a22148c7368e731c7e1a6c72a4043806e38c40398e690086135c2748e5b1162398a021c0371c6201fc72d88b1008501fe01b8e31063239b432482cf009e0a6c17b80731cd2194c311867b104620b42fb4043806e38c418c8649059e315c28e403780fe396c01b80431c1a192402d80731cd2135c0bb8683013220820bbc29d0dca1c420a4cf9d1c4102661628c5d1c4101fe01b81491b1a01cc649852b20fa1c4201bcd1d00e639a46db803700fe39b404c8e5b031605440a58e630a26357204cc0731cd205dc739864f00fe39b431181491b1a36dc11185250cfe398c414875b013105de03f8e6d00e639a40a48d8d1b6e38fc39384db0ca610bc5ff407f80e639a403f875b105214448678e6280ff01cc7348db700fe02662768151040a0262021c1491b1a01cc7348db7008607b40bb88231eae086e72a8e3e82ef347473481770436396a0bbcd1d1cd2088c2968176844713b42928e628437136c29041ed9cd21cec7ab8823043607b41818e5a83db39b4734852d03d9086e01f8e210c52324c32085111cc630bc72d86750b2905de739864f166505260bb8e0d007e38840398e691b6e010c0a4832b066239cc10d8e6d0546088c68e42a38d960f1415143038c52194c33e42a39c7e01cc734885f1b6d088e0398e6902ee38346db80430c021e5c3ad84ef17d9086e0bb8e0d00e639a43148517077235720eec301068105262478d5d0a2e07747368e5b0c020c0c3c98f570f72208c1af81491cc6148c0f6cd2d1ce5077632986290a2e39b48cc860082ef01cc7348db702ee000401e80371aba34740f68e21065a415c3cf87a31dda20d43fb882103ba396c26085131cc507b6324805b020a0d5464982c500ee31c47c287ef1cb639b43378e731626086c41c84c7107d05de324805b020a0d540398e69192605dc68e81ed058a01dc63887ef1cb619bc0358e730436131c83083930fe6357441a8f85162639b210dc2c50bfa33f48a641ed82ee34740398e691c420cb482b879d0f3e1e8c7768761106a1fdc41081dd1cb6130473185110a2639b46ae8141019631120eec0731cd2192464985950cda3d3c739417780e639a46db8205017f02fc26381771cb613c44378e6282ef02fc26390ef0ea63dd402f9060817f43bc3a98f7517f238840a28c9321320a2c72d818b098239b403fc5111cc501ce6db8c9300e6363403f8e31017e396c1418d1d006e05dc710803f1c1a0a1404182a282ef324c1418d1d006e02140ad828500aa38346ae83011c7e087c609879121dd02fe03f8e3100e636346db80bf1cc6144c6ae803d02ee38842898d5d0196050427e863b0a2239b4622875f0eca20cc3cb8b131ce6106c16382871c1905de2898d5d0cc214447368305218d02fe0398d8d00d601fc718863b1b6e14e40a4817703da077402784a70aba02fc710803f1c1a0b4c4eb831f17f60bdc1cc86e91cda39dc2fc85f7105e210205fc04f017d07766db807f1c6201cc6c6806b029207b429c8d1d02e200dc26a900b1c4238fc10f8bff010e269c3aa85f504463d5c64981dc83db12a464984c70a02347401b900b0436388404987550ea63d5c7ba84af095a17d42be81dd810241fc71f8e931c1905de03985390a7902fe85c816f059a42e403b866904ee3e4c06181ed044d021e26a88ce80ff01cc6c6863b1b6e324c03f8d1d0506013c28082d5103e396c739848700d6196404385130246059c6ae8e21018200f4065826f00ea376c2be81770965021e64982830c761404854407f80e636346db808900be00dc10d807f017e0b4471f822d1c1a0e8c0aa8e63177e13ac04980870eaa396c7ab84f30512269c31786a902d505566c6805f0a26357469187551eae0a1c2888e6c817f363431d80bf0a2613f420d8b5b1aba39cc72d84d91ebd02fe6c680891cc62efc275808716b6396a043c05f01261d4c7ba8f9d1e6e38847fa8e7280ff36dc10d803700e6363402f808900fe376c04180811cb6388426c8661010e02fc5df900c817f18ec28984fd083635747af8e72810f136401b805f05a241744678e3f1c1a1d547318f570a2614446098d5d061239b203fcdb7043600dc0398d8d00be02240e3822500fe0b2c71f8e2103ba2f440488d5d0a262efa03fc08900fe021c33384f3145a3034399407f9b1a017c0448669010a303472d857d177e136481c40739b6e02fc039807f00fa347472d8e21006e17cc26c832f1efe3e6a05fcc9302aa38341428e5b20fe38846db80bf1a3a00dc26c8fe1065f30f471f428589e63f4c73f9098817f324c83f8e2100b60b4c1418501017e057c72d8e311cc6134464982831cb6140431d87e9083639ca0aacdb702aa38847b88e31050a)) (q (ReplayFast.packedGroup 6 0x324c044803b09c200846ed80610086383445a90b31c7e01f473b8213177e18c45dd8092808700846ed801d1cc638fc0058e4d0c6a138401d8bbb1a19008600e8e630cd209dc0058e4d192605fc0408cc91c7e22d41958e0d043e00846c68f7101a238c42f08d5c8043002c72684e10076017c0a3865d012e35743a980510ece40fc018401d801219a40058e4d003a347401d8021098e13dc72d857d00ca020471f82bf043e0f142f780971cee1d4c3ac8f751ba20fe43868e7b08d238c47b88ff51b1a406473940218042007600485790a064244019857c8013002400e80219a3a002c72684e51669002600e8d1d1c7e09dc0058e4d1926131c0108e5b09ee02144268e63116a0f1410f8e0d00863dc471887e502a2357461880d100a21d4c6ed822b0ee2018400481de8087002c72690eb1cee347410f8e63177e30c43ac8f530e1a39ec2f285ae8043007468e8065098e38fc0058e4d095a1fc43fc8f330eba2d2c61d8e772166383200ec27700ee012c8cb832b003a00cc0bf8589098e13ec018813d023e396c0648d8d00d640b4256401d80ee465c3348f9308be324c7418e0d1bb63a341f3801d098e13ec72d806f004100de3f28d5c8043002c72684ad0df21fc200ec04b04ee01dc3348f93072200c420c919708be324c0058e4d2172030c00e8e5b21221bb448f912e803b12a426585931661002e649803700b2002c68e801d1cb60084734863b0a0241c473b80431c4219a4741812300ee0b3415e8f931c1a398c71f80c300663a3424d83a509a215f45d24043803a00dc0108e69001634742808043006615f42c98ddb07fe38fa021c0211cd2002c68e803585aa0b4c718803f1c1900860108e0d003a396c0058d1d00e613fc73180350fee20a46544035806a0084706800b1a3a01cc27f8e63098e007472d8653006e1a5c2608ddb1b1a16240ae8157008500d60108e0d0016347403984ff1cc6131c00e8e5b0ca600dc01a88211eea1a5c2608ddb1b1a01e4710827705920344021ce31138e357201ac0211c1a18a403984c7003a3f0c72d402180e6002c68e8037004239dc2b68351076e42cc76c80bb037d008603984c7003a396c32980211bb61a5c3fb88290c410086324800b1a3a01cc263801d1cb6194c01b8059192605fc03a82211eca03240108e21058a02f414d829d052e04f417683b1083e0f7c12e82b91b1a0cac817402180163474039803702fe08840108e770c4a01d4263801d0ed2396a010c56d0f3100760058d1d19260a0c27a80428017324c02e8e6900fe38340108ddb0016396c0418284801700dc02e8e6900fe383471f8c9300b200846ed8c2b1c42018c137817f043e09d40c48c91090e13640438d8d00f6034400e8d5d019200d4005873f0fd612c43aa87530af215ec3b08eed20020f141e483c7041605f412f8fbf213213f4731814d01c2038c21682e50811021e03f8e0d00ba39a4649803700b200846ed8c2b1c42198426c8e3f043e197c7398663013238c41688c9d181a35747318035010d02665f9814521c61e8a010c05d1cd201fc7068e3f043e02240e3822b0042396c2c9857d04b638841638a30804300dc02e8e6900fe383404481c7045638fc10f863b00b2324c279828502b641c425380211c4239dc2ae86cd0732274476c81ba80ff00dc02e8e690c760164649807f1cb613cc253856b017e376c10a9045013102fe3338e7f1a7d026601c809902aa398a04cc03700b20174734807f1cb6056c710806309e641c473b803909d6025c3aa8f57204a38fa03fc4d900ca12a401c807f1bb615f410a885480ff02647108277006e017473484d90072022402c817f010238fc0188c3b00fe03243aa87571cee1d843ff907109fa398c05f8bbf0a7d02fe13b8f7101a238c46ae8d012065026601b805d1cd2136401c863b00b2324c06f86611bb60264731851309fa14446ae84a71cda3efc3178287061230e43c788471822083477683c5027a04fc5f48d8d0656097c6284099807201747348661010e07146c6407f8c6600e461d83a52191017602e8e2100fe396c03984c7011202fc731809900fa020471f8d8d177e376c2608f7f181502fe2898073093e01747108089006e016404c8021010208ac42981bc80bb01cc26380371c7e02fc47c8e311c1a09d40c581771aba0c5c1a88e770c4a01746ed80d10a26131c0448bbf210d062e32a8073098e00dc3a9875b1dda20a440086211bb639dc0bf83511db21f0a0bbc035098e30f205fc073098e38fc33c8089006e0d540c58d5d017e388416f865511f20fc4706875b216605da05fc03500e6131c03f8e5b00ca4384706809900fa02046c68ddb042602fa0c5c073098e00dc0f6818b00ff021403f41ed86aa19e40448e3f1c420b7c47c8e0d04ea42cc73b862500ba02846ed80d11b19026604c8e3100fe396c3298073098e062c6ae803502963e0a0c5c08900e619e4289850c82ef20a43108e76813301fc72d8e3f006e087c1948e0d0c920b0c62b90151aba39b401a87c480ff09dc03984c7006e324c2788e6300fe39cc32780991c620ecc7068039166620a43ad8d211b1a38fc10f8d0d0016376c0688d5c813301cc2788e63098e21bc10f8e3e80ff38fc03984f11cc609dc26380371926087c4378e3107660cfc7068f3b0c5200e41e290f11cee01fc7368c390d06) (ReplayFast.packedGroup 6 0x1a146c64021800e39a401b882300162bd47264009801639340038e690d3e001c734807120c1001e0208db7007e383401a80091a3a001c710800b1c9a38fc01084fb1cb6212435f8dda8043001c7108e3f008236dc01a8021001234740198b1f1bb5010601f8e0d006a002c7268e071c7d00fe0048d1d004200fc72d89d704ea00d40038e21001639340218db72166018c73b85790b2618c42af8f9b00ea05fc2c487f101ce3ccc0204043801639342b080430cc639cc0038e2100123474010803f1cb6198402680351b82376c03a806100ca140c0af805d0182363445f8d5d027a058a030c0430cc639cc0048d1d004200fc72d8035001639342b080071c4219846e08ddb1c7e01d40c489d7063e10dc0268e77077a18c456e838d07162ce479387e30af23dd4035820b2032030408e8d8c8087010c03080091a3a008401f8e5b13ae09d401a80071c42002c7268e3f00d615e42c98f9b0fe21fd47998f5300da36dc859817f0b1239dc07386310abe01060208d5c80db15842d6406b8012347428180071c42008401f8e5b006a002c72680631b6e01945fe8e7680cb38fc10e8e63001639342b08045006a045c2f2870d1cf5018e71f80071c42002468e8021007e396c33089d7063e10dc01a800b1c9a42cc73b855f100e376c08a8b151fda317a030c0091a3a008401f80071c4201d40528ddb0afa164c5308e3e8087008486d403f8c7a199c49940358042002c72684c70996396c333803521b6383201ac021001234740058e4d0996396c26e8e6305f23574263866713fe39b40038e21007e0c2471881672086364431c804b1cee340c6db83a900d900860048d1d000e00d471040099c7e001c710800b1c9a00ec00480210f461d6c61e4021800e38840058e4d0076008403287ec8043001c710800b1c9a00ec0108ddb10321262010c0071c42018c0058e4d007601ac04480611cb6010c2918bbf012a1d4c3b38e631b1a00847068083169639dc03987731b6d01ce13a80071c42015c0bf90b300620b440648e31065a0462035c0611cb6008470680071c42002c726852d1ce646d471882d1193a357468387731cda40546db4061800e38840058e4d007601843fc80658eba30f2030c0070291008600480210eaa00de79980368087388473988bf1fc900de0058bf71c9900860038e2100163934004803b1879002600584e51c99001e0058e4d000e0b3468e84e50016393400382c71c1a002437c8754801300246db800b1c9a001c1668d1d007638fc1658e31058e383413b8bed1a1a36346ed80d1006d00260058e4d000e0b3468e803b1c7e0b2c71882c71c1a086440687970eb643bc6c680091cb61494731804309c2203a004c4cf17fd001e0058e4d001236dc0038d1d00d638340108e311ee2363402f8e3f09ca0b6a010c06b1c1a008403080071a3a002c72680091b6e05146c685251cb6133c03282db1c7d01ae01080071a3a324c0358e31029605146ae8d8d00a601f46ef406b8042001c68e8f71193a363409f8d5c8043018401080071a3a002c72680091b6e0114334806b1ee2363402f80910eaa1d647ab8f531c7e20347068cef098e13dc72d856121023cdc6ed8fa31ce501ae01080071a3a002c72680091b6e0114718806b1b1a01cc3f6875d21dd01ce718806b0042001c68e80091b6e19a40058e4d00e639b44ff84c71c7e08b4407899f1c1a204c0b44073800e34740048db7001639343168de680df02146ef406b80c200840038d1d001639340048db7008a19a464d8525078a396c267806501261d543ac8f331ba22b7473b80211c7e1c348208e7a80c300840038d1d001639340048db71926398c27080431c7e203c706806100de01f46ef805302e601aa037c00700860184004802102e201ae116899e80c300246db800b1c9a001c68e8e6309c2010c71f880f1c1a00840228f71193a36346ae805f0196024c3aa8f330ec2126407085fb031d010e7318d1d02a22efc7b88e308043001c68e8009040a36da003c00b1c9a00246db80450cd2324c74180771c1a465c19580211aba001c6c680cb0086398c0a180611c6242d4739806b01c60c247368bef098e13ec0b18e5a80d718d43b2876310621f9c1d38c091cda131c5f740619b1a3574731814300163934065863503b9010e0058e4d008a140c4ff8e6d061201847188c2100861d9472d88310a46408473940618016393482186391c7e39dc1d1856500d9010e0058e4d099619c2003c0211aba002c7268c931d06383403b91970cd23e4c0048db71ee2083c7188e73000e398c281852513fe396c73684cb1acd001e180800b1c9a053c0038e5b212213ec81e86ed025613746f44021801639346498e831c1a18d403b91970cd23e4c22f83c5001236dc024805d00423dc4107834502ae17ac6c890b9017a396c26381e31bb601bc021405d8a06313a010cd8d009201dc0048e630042017472d84fb044e030a02ecddb00ce002c7268c931d06383431a86691f260f140048db709521324021c57d1ded0086024800b1c9a324c7418e0d0cd23e4c03b80091b6e38fc8798e5b0992002c7038e4c803b42d473940098cd209dc0058c93001215e400e80211a3a01dc7c9804b2122465c22f857d02fe08842c48b1507ba00c43618ee505e216e420f80d7048e03d48538d8280430074731800b1c9a))) (q (q (ReplayFast.packedGroup 6 0x266a02ec003132501260018988808f000c4c04045800625ca021c00312cd00fe00186fc8077000c0fa40398006255a018c003127100a6001861e8047000c018401b88460f8a00ac4230da9000e0018014800b1b8c74a40038406000c1aa827704f209d416c85f10a92008c002890512120ddc47d88c306de170c1338e0f0896236423887d702363b7c42c8c4b07aa117c4814005800600a430c861304ee0da471180051b1e00e435e8e74800b000c01485471cca05740ac836d1abe146c72082771a3e09d470782dd000a1c8473c843b074a251a002cc950c1a006c38d8f0b000a0a4472e852b09e63dcc2534039866e24d2016c0f70bba04a460d40238882041a001c2d90052151c01f813d0c32184c13b802300760564016834313fa131c00280450006343c682865b00d20cdc40d82a48007131c13b8275000637ec6bd803900be2fd2001c4c7008635e47ef80031805010e2638042808b09dc13a8e051a32361470c85a300d2196c19b8fa6805b00a401d80f702b2151c01f813d06aa18643098023008a3c2c210843b0e32011c06c802d0c3a027c641855b0b7e175c0db895f119a112c23887d912fe170c794404793fa1af41b4890c808b183413b801b04ea104463b8c75190a2fc402282ff1902145c24084a6808b131c13b827518ee31d46428bf1008741642d1403b92d600a42a3851b06da00fc30c86130046011c01d84170686011402189fd09e62baa022c6130c3200ec1a18443082e00a41b687170e32151c28d8045007e0d54011827b020a04a478c87c106de11c43eb87d91dbe1de41ba8189077a01243e38e7f098a14bc2dc85728093183400d802d0c3a129c7e0855b0b7e171c12c866b11d500ee014804706d20db438b87190a8e146c022803f0fba3c2c1b7823917e200ec01187fd045e00a409e83550c1a09dc00d827508e2303c6478c7718ea1f5c31980cd0f960e8436082890f2a1e5c421875b0dae168c2ae84c7094d011e01480450a8e00fc809404581f20d4a020c54701ee147201fc02902c205740b3813d0c32184c13b803f0b76146c29a8c77185a303c65e80690196321c32a86bd06563f6201fc03f005205840ae81670086010428d40438c32184c29983430e323c2a020c6130c1a165201fc02902c2059c28e403b888e112446e40378b9a0dca019c8591dbe174c0198256806b3b7c42c90e5006744ac4ae40218aa2176425e8692803b1cdc21a85ec801704cc0968031166e254a004c3df07ba107a003c06701961d0a000c0010016393400384e31cd1000600380090016000428780011a3a002c72680071cd2189c00e87530eb63dd44148c07004100760008d1d0012001c734800b1c9a007429284b50972363402f8c3709ce36dc1068215212a376a00ec00b1c9a000468e8007007639a2000c0071cd200cc7108655003a38c4004800b1c9a189c33f80a1104620846c68f3318ba396c27c8e631e7a0004428858a806700747188009000e39a40058e4d192601dc019864d0ca6396c27c8e63006a00dc73684971c1a0b143f786471cee03142d84037800e39a400480330ca6396c27c8e630c9e39cc0058e4d0d06208c79983eb1aba00dc70680471efa39dc36d8346806f0b147c24033806e002c72680071cd2189c0238e0d058a19fc4118f33008a36dc85986651ced00760058e4d000e39a431380331cc6007433f8321180a208c02280471aba3ccc6db8e0d062e12541a8855f1ced00760038e690caa193c00e8e20806700240038e69001600cc7264037801639340038e690c4e31ca019c16709f2185c72d4009801234740038e690016393401b80330077133472d4037800e29cc73440338066398c71f800b1c9a002468e803b000e39a43138d2110ee36346ed852d1ce6193c3408d25104635747998de7187a36dc710827701a100ce71f800b1c9a002468e80071cd200cc4148c231cb61d6c2928d8d00be087c2734033801639340038e690c4e3f0c010c6811cb6001c734864f0ded00260038e690042396c32980091c42002c7268033058a383471f8e0717d636dc4118821111a3dd43154033800e39a40108e5b0ca6002c72687090066213c6db402180420024710800b1c9a0b1470680370df2208a01bc0070d0639a2010c0211c6200d40048e2113aa15e47aa807704ee002c72680071cd2189c649884d12260f1422f80c3018207c43768e8d0256376c2c88d8d00ce156477b80311b6e247c78f4035800e39a40058e4d0092012c0268d5d1b6e38342b0888e8043002471089d51eaa01dc13b800b1c9a001c73482c9083a21344898f1f004236dc3f087ed0e9a00d4026821b1c1900d603b82770c2200c40f8839122c1008602580330062060c2c84009804238340048e6d063238c401a8e5b006e41446c64037801239b40038e690016393431380211c1a0c6471880351cb6472473980370a4e398a01bc0071cd2002c7268627054d00d60108e0d001239b418c8e31006e00d46c64037801639340038e690c4e1a140348e6310a21bda01ac0211c1a002473683191c62001c734865500163934313852d1ce621440008c72801300847068275000e39a432a800b1c9a189c33f882310423ccc7768d071aba002472d8035059e38c471f9057100236346ed80d10fc236da01ac0071cd2002c72689c505f205840ab8e631c62) (ReplayFast.packedGroup 6 0x378453e8ad90b860562101c6ad0d4e00a20facad903aa2c220f6cfc71b5506e63398704828307b45b6411995b22c240a0848280d70bac21e81b903ea04640228fdd00d507d60cd847483db0d745eb41df972e0d6c5eb41dd885609120eac57f090506e621e8c7a832b06540dc41c599a606f6804917e801b2c2459f86d512162f12003c00d000d004e0068012837300343024195801a1d220bec00d0629057e5cb835b07c5056e1ae815282b3172c2f388170ef22ec47c08ad8829f0fcc6464149890615fc0a0c141029e1e0a0a3c0eb0191006678286af0b7e1b1c28f851d1ee619147b080190ab5030621d869d0e2e030209fc0f300fd045e377843b0372011c03f4101a2ca066c78c81fb023203b403540e788ae08cc76f885907aa1f2a068c38b150d0336175810106c20c92060c3c104fa43da058c5570051004621f8480801b045c245848901ce04fc8c4885d0b9606543c085c30022062412183fd0e521bc47c880cd001a08c43e888030e6e1c3c36886e502b2250a008c0cd001a0044073813f091612248c487850ca202c41da815e8163003432880b1019a122c24480e7027e462442e81170b961bc44ae87290292114406040b1801a1cdc3898687000500460068997022e122c24480e7027e462442e85cb01a202c42e188170bce14e445780110b4a051445540d1816206543c0813f01ce115c22a8451112a226c45180cd115e004436c81fd0e060342058c0e7027e170c2d381950f02305400680b108ae114406688ed0022250c4a781fd02f903364cb800c8163039c2d585a7001a02c4073800d019a265c00840cd827e039c2e18117091612248c488170b96179c29c8146818b1ba474a40b1932e25c2006c0e70b96045c09f85c3091612248c488170bce14e442e80b1001a0314453815b0b4216ac4b2895b0aa2463c4a68451028903160738117027e122c2449189032a1e043ec8427089611bc76a821d1179003605881950f02122c24480e7027e46243ec8117037a109c225846f1daa087400688948163083406281bd11ee0036073848b091204fc8c4885d069e170c08b85cb084e03340068775016106f607385cb022e04fc2e1848b0912462440b85e70a721e1442e88e522aa033486686b112ca06de0828d96818b031465c896d01ce172c08b813f0b86122c2449189102e179c0ca87810fb206f2062c1b701ce172c08b813f0b86122c2449189102e179c0ca87810fb203140dec42708963714238814f1115031607385cb022e04fc2e1848b0912462440b85e70a7208c442e894d10f61144062853b12ca05144ad41b781ce172c08b813f0b86122c2449189102e179c29c885d0bba04a440884430e561ac429a4117822e1e040cac13f01ce170c118848b0912172c2db4117822e265c4c3813f0db21cbc8448948822f045c07341938dfe1bec014418f81b21a741b6418b8bba04a42a38534830715445ca417d8e0625a20bbc73707b105ce356872482e31a9c7664169896a150c7de41658a9e08dc2ec809f16f616fc09081250ab2008a0b1c5db046e150c04f85bf16f61564023413f8f8204fc4cc414b8a86320a081ceff020504fe46a814b027e22f42d389868023058c2d3801082c722bc2d0897a827f052c09f81630b3226420b1c5cb12f6058c2f285e3019a04540a4416392f6167c4b8848722ca3c640cd80fd0a8612e4728415f91da1694474413fa2ca3c640cd813f02af12fc07e413fa2ca066c0ab813f02aa164a09fcf19090a121c383813f02e9056e4b085a7114d0566242848b0b82159a0abd141090a121c78c813f8a2e390a096c441027e1004096824882ab07bc78c80fd81da03f4011414d8c7218dc0ba414b829605320a8c49f0dd6150c04884b71fad053689f88bc829716840498990817f127c2a7851a80231664459400d802200342458489046611243e880bf0fae077c1e7846e819b122c24482330f9e115c066414991e2166447640b18916122411987cd0161051e42e81458e561ac47e041438bb615447a5413f80b241c489681748267460c8b281fb0336011a096c51702e9048e3578f0881bf39fc040823d0476320409280de823b04ac040411b8356092c380916f081a03b466c806b0046102c6b182608233118c0228260822f1cc44b6403387b600cc155837e822b459478c81fb01da0322083c4611ac903ce07985be81eb1b4478240f38aaa011a073c7c11331038e398846e81c339fc2a8823d047603840f784bf2241038601c8023094a15c206fc4a500450346746889e819b02fc065c58112b903260cd806c818b122c24485cf0f9e221a061c42707ea41b460a40c18e06238205fc233091612242db878d04ad029e05c80a6817b1a7464140b18892180c2ff885d0f0a1f644ae82572052467a056c0b702d5029622582e5084a0752050c45f05560d2c04cc419150d025e76f885902c90256371826b02e9024e11b8e7e81231b8c2b785190aa61a94014408988263c32043c0870112285c0cc8a70811306440ca8aca810f2ab45298193174500761648f928007000c00e400b8006002a042c0030b69020600180ac80ff000c189407d800602c203cc0030d2901de00180f280eb000c1eb407380061b7a038c003166d01b60018b2480d7000c586406980062b7a032c0030bd9018e0018a3280c3000c4e7405f8006)) (q (ReplayFast.packedGroup 6 0x9ee1ad827a84f304f413c40798c1e01e20fbc42b03ed05560f28154830f00240c3406f93c601ba14dc45f0a89094e1f78252852f11242844291885a335a147c859028906de42e878522aa433435881b68513115c25a85d91dbe216412c8257020a071c67b90930d621cb42cb4287866a1d12142c35714850a0e22383571715099601d826485032e1c13dc35916c509e6612835d1691014e14f805700a6092203ccfb100f103862ec80e084c7287c2d38ad4801300242a442098412342410e8d12846b169c5ed40098e6e0022112ca490b4a291a103d12d0a3501ee7d4807b0435080e0c9871283ff3cec38586691942164a0fbc38303222bea0a4c73113f10356397909e81a72f4c2d38a6e810715442c680831fcd0026351800880ab0d6c4bc40178b860522008c199011900262ec80090042004476c80e1002d00467f386fb0406004200bc5510dc6331a004c5490012176411a8017096a2cac24d805503ca07bc1cb80d4802f3b640048017044a07c478286d101a6169450140d5840e17642c681f70b7a03540ff883b00921192069c9b913ea27ec4f480d313dd08d600481eb0449005e2a48009002e0892117c23b0edd08961038593048e176410385910aae080c2de8c1f097e089411a80490a4a096c7d4851c844b081c12385d901fe08942c8851f0aae080a112c04f00b2089200bc00903d607bc0f281f10bb2005c595839703ee3e7c0ff804901d608f4232883a83ff03fc0ff41f78bb207dc13c40179db200240f781e50b0e005c11780eb046a08f4822422f81fe013c79c401783d607bc0f281f1002e070c1164017897a03fc00b82eb03ff10fc357874e802f03fc7a4801715ca0df414782dd03ef1c347824173887e1b840b941718dc200a204dca2b010f169c5824009801212d42ec8b2b02d2027c2a185490d5e3c1428c851d00aa1b8425180ef00f6018401d813a80ab10fc25a85d91656164c38386ff04061c92004cd111db2098c78286af0bb21c0c37086db001216442c98559097a12fc01484770a4614b402a40098e06000421f86af08ba461c0df85d903fe07dc0b88087188e36cc6d88dab0b7e188c2c38daf04f2026c7cf80091b4d05c60fb81ff1e0a1b6c3708703087e1abc22e91870bb214ec0b8858d19ea16f413c85271f3e11dc004822e84f33c1436d86e10d5e10fc29b823500c203fc28f8f25009e0c8c19382dd0d323fba0b8c5d90b0e12f42df8029190a148c0b842639db217642a4843f0d5e3c14370870704f21b6c2c885930b7a156425e86c900521ae423b82ef0a5a098c2324279887e1abc22e81bf0af209e413d80871b5e36cc6d88623095509ee2d285ab14f109e62ec8587010612f478286e10db616fc01482391faa3cfa02ac5190a3a015411ac23501de008a13bc24b0a0900c621e8023006231ba13ac35b149d09be0ff81f7004508d611a802284d7169c501425f8896334212ec44b08aa2dda12dc0470ab241146b7424b8d0e1a2c0144247897a1bfc2c9423585da035a117c67700510866211888281d707bc10c403181d600c2111c391107508862ec8d6f1fa2163210fc0690826458210dc4bf0b2508660f2802281934604209918303d604bc03680c922c1084e2e6875109bd061e0c38548840b1944006415382a600340c3912506363cb477c915707c2077e21a860b034f45940cd8f2d00060acc07e41878e6e00320a9c00d132e3fdc79685150e6e28140a98fcb0215057e2d38b6882a7083c53e414d8a762f720a0c7ad0e3a04fe352803e801b1f040064123887e451207dc235070a0292006c00d17cd00de3d48423088e0b945b08aec806303ec011400d940a009c0068bd715b200dc09f844b047200c429c853b17ba17743578f05190637846ba8be3176204e40cc81df0ac500c621f85c3084e172c1f1815f0bce0d5440b87791b8a036409140278e622f5a006ca0517ae112c0d3814116da2e2c01887d71dbe172c00681011612096408290bd04ae071c42c872b0d620bcc89f802717c617040a985a50a722f745bd8533019e1b7464c84b91e3203f40cd8187072a00a40a686e10d5612820eac42910b2455432b8edf0dea43441ea81d30756065613f82810329009e0d481b30dca37841248c17004e2cf43558515071e0f4415d41a7819a00c20a3c1a90dca378418e8248806300345028bd71db204540184119a2ca069c0a38f18806f2b642e18b0902320752018cb6d16122e5c212803680270f0c009400d97ce28140068bd7006204fe3988b6d15b2112c2e1856880632f5c3988a05001a050409f85cb0896459478c80ed040a14e429d8a7d16da2c245ee8b8b0fae3b7c42c825922aa169c08286b117c614cc25c8030827f281410285390a7629f45ee85dd16f604fc107c5a717c50816502800d17ae11040a08a7d16da054c2e08be30b5605445ee4071a17a01c209fc441046e04fa0fac185214905660c2855a801b2f9c502815903be0bac59f8355087e2f5c3988a7d0896033456c84270b8607040068bb118be3c045e280d907e63c8a0acca051db205640fa8a7b17aa042c00f8baf15ae2c1c39783f5089208120fac1591db228145eb873103e90566133815917cd0816442874b17c1056676c8a0502b214e429d8bd714fa2e5c56c8bdd0a921abc223842719061cbc2c28be282b33b642a486af0e5e) (ReplayFast.packedGroup 6 0x6c414689d2835701340fe81ab0d462dd20d5c1870d4606ac08c8ab4835710fc21385c306b60f8c29d8599174e05445d6404d809a279402681fd13da3be44dd86e50876111c23382df13ba0b9421382310e622e2c2b187d7031231243e5404d83fa01340d58b748267170c09941ab9df22aac2e18b490267112c3988568809b07f4026873108ce0bbc099800d156a45940d58599175904ce177813315690bbe2e18ed716a10136398804c80bf0b94148404d809a3be4233805f001a0bbc2e08de115aa192c6748511022d0bbe551815b0a7616645678dd715a9017e1ad84470baa2a8c56a84250506172c2e087d70e8221642d28539028a2b3a026c35b088e119c2e184270ac63b5c0c48691071a013400685c90b321d0429c811716d50136348838d08261b941df81eb0452013402f42e988e21f5c2cc885904eb221c4f841fd88ce07f452d89ad149e09d416184470dca10ec4d684670d461c94521869d05060b9420382910b961f5c06c8a1f10b217741278c6d03661cac0d08a790d62011c2cc8537001a12d411a429f8b82056a0fec29f0b42119c11c800d03fa1c0c73f8c4304690b8e73f826a853f0a7c23382390b42169c0068e7f17590a7e7ad846704721a8c16f844b053e168400685db0b4e3d8c5c9429f85c6119c14f82e78b42003214fc2390bb63d8c14f42e39d9e0a0c5ac429f8fae21642d585cb0e56169c358816917b50a562d38b6a851308b41a8871484d3078c134427f8a8e44bc18e816a83af0414171403781f200da0eac5d3051103e607c86af06d9067e21d8e2a82fb0e440cf912882f7143c4e882e082df40248724037806e05dc5ec4165886a0fec372829e82730a9442e412782d605bc05a837681a3118c09382390bba04e42a3832903e902ce2a78c82813305944054037806e409c04c8bc716de459c56d80b317663d6c6f08fb90d4a1aac5f38b410dca064c36787110d1200a2059c233089610941f78383052a2f9c059872f170a0344235843117ca1b8c3d6870f0d4a064a068c7d70fb21f2c3bc86d917ca29dc0c4824105f60bf2059c3ef052a2f9c2e98425132a1b4c14b87d70fb2075c42c80e70ef21eec4ae82e905ce1b640ea8b0317c9026601b8085161602cc01b8b41055602e41288bdf17ce026439781410b362f92059cb0b006e2dbc0bd80d115b62c2c53f845f084a2ecc1fa819102fa0d545a082ab016636ac39781bf228a1b8c2068b7114523ecc495417d83220fd4119844b084a11ac06187d70fb2171476f82fd17ca439430d83810dc6071c5f38e950e060fb48188f551fcd05ee01b817b01a33d6c068417b888229fc225803716de10945d9805307ea05ec235858306aa1cbc5a0806505562b4a0bdca7f006e1f5c76f90e50c36071c1938be6806f00dc0bd8b0b22ce2b6c11881f9062905ee01b8bc716de2e64172842504660c547ad82f9050500de01b830b161500de5b78b9905ca0c8c223842504660bbc8b38adb006e11ac5c5872f1eb605045d98be50db21ddc3be87cb0f560e6c0c7403796de0c8c53f916715b608cc1728447084a1f5c3ec8edf0f961de43d490cd21ca05ec0c78111022609f401b843b0a9a0bd41868be4806f2dbc212832305ca1ea40c787790a8e29fc4ca813d17662d0401b83a1073e09fc1cd86d9016a03640be8be50a3636ac2b68d2685df2e6422382ef0fae3b7c866861b020a0c245f3432d8bb208ba177c2ef17163d6c5d941f99bc207ce09485dd0a8e14d403c8530810b049c42585dd0272151c29a81f903e614c403b8f771e3e146c25180848617118409485dd04c2151c29a81f903e614c403b807906d903061c080c0831f43dc0c7830a865316fc2c3853083eb17740fa430d83121a820fac239025209842a385bf03ea424a14dc6e5071600fc14d43098bb20a4e11785d90a8e0d9c2988079097e0a4a0a0cb85028100de3bc8037048104fe28e8871027d0bf63dd877904820eac1d6830905fa0c32149c0770a3905962ec80f7046e151c0b2829280e71aac03943278e0645ac5a0432585ca0a0c3ed90f681a30e2c37280d121e9014e220914900a50c8e1ab8b6e864302dc115431f86d22a8218ec12500450c662258bc2862f07c4115431597322dbc5d980a5178d0c4e4c590cc813302641e9409d813a008a143c2871d390c4605b822c835b071c115417d82fa47920cec19d035a008a056c54b015909ce13882730f950a161428a6e84cb176c132409788961ddc3bc809719c90a561c18294860b041418840a586ae0fbc1c180a4860733e4515430187de284a111c2eb08be088a17fc50f0cce141a17cc0e70fad0bbe1fa842308d50bb68828b3e853f0a7c41242df84f243f2159c2f105650b6e1fa835d08e50b66225858281830d5c17280c085a710d424842d1932e2eb2167c997171d0b2e0fd8fad22c90b26212814e858b0b1479742c78a7206da162c5390ef206da161c73114dd0afe5c88a34857b08bc57342bb832e063400342b98e622d8a159c45f1f290a6e14d90f481730da415580b915e1085e3988afc8423109c1598211233e1ddc10b8cb085673b542138211043a467a153c2310efe45e2152c45519650a8e1478776850312d4140429f8826339a112c225053b16ac2d38b88846b177c80e85ab04690a062ec8f7881c7112c07142118b86084213cc2790501)))) (q (q (q (ReplayFast.packedGroup 6 0x9c407341b38366422c56441b38366422c5e941dba11627da0d9c5990b4a076c0d9861517ae2f34039c6cf0dca10ec03987250d4a064c0af41db8b8617348bc8f2f0ef2422c1638bd68367422c4fc41a186ba2a2a0cfc1db052d06761c58fff033a08f4159417986ca0bac0bc40218d460082062ca270b3e288a010cf5b018a01cc1cc807b08761b9439286a50536067c515802114fa3ee4532402180e610ec37287250d4a031436780290042064c2ef901d02bf092c388414f8352285a062c073073201ec21d86e50e4a1a9414d908b018a31546a481a1043606cc5e7808b089217340a784250b42057a0d9c5cd03661b3c01481ff0892022c0a78425052907fe0ff85a7176907fe0e681ff19e1086e0cf8c55013507fe35884bd0bb2012429b40c580e60e6403d843b0dca1c94352829b211607fc0628251043616842d581511795094610d81e0849f3ee455c40c583fe01cc1cc807b08761b9439286a50536422c10d81e1018a09262d58bcc843717341088449093a0b2455141ff833e07fc103c5a1161107fe0cf85ab0136031458041d3885a332c795411f85e2047c07480d6835304ac04f40738c0e182403940d1810a03420cfc39904ce01ea037c73700dd01ee845807a81ab049409080770712008a060cfb914b9026634782e080f71a8c0008165009a10ec03d86e50132114c2d082c3050a03041c5897d0776062413e859914f229bc86e85630d3a0c9450640c1850a0b0c2298a1f14de109c23887d71dbe0ab453240998b4228aa03dc00100f626f404c81f480f701ec7ad80010132166462a8fb914bd02662d0800080f7000462a804d0b421664512406f818e0dc406a4001a1160002020c04101ee081a000cf5b02ca01340008bd7161208cc223843b0dca1a8c392872116da0d5c172842505061f5c3ec87cb0f520e040cf405b95aa16945674001809a05940e980c100f6173421d86e50d461c9439086ab0d4a064c0d4806f00b61c44612837b013207fc70880011c4a005c1e689f2835310ec37287250d561b3c3528029097a1a8c2e684470352151c1848fbd020a1ac476e82588353173404c8017042226b204cc9bb091a2a8a03dc04d013210e437287250d561a940c986cf00523c6428a85d9097a01ec29840c183a606a454484270462111c21d86e50d461c94390816d15d22e2c2b182e50fb2062406087448353415421c86e50e4a1aac35281930352026a0e9cafd04361b3c21d86e50d461c945b186ab0d4a06c4014802100b6074a10dd05517a610e437287250d561a940c985a714de06a654c8439036606a412780ed01fa03ac10d405b9532151c3728309024a04840ce807700460efc02d851a83a7151c2ec8309045e04940908077004629a4251851a813310e404c41c58b963cba0d8c5cd13f2071456441858b86170456a41758bb2151c8ac416d95fa0d5c574416596ea01d6845807481ab00ac0b2408d932e2a9a03ac6a3011a01d402680d50c963d444ef80b52322071c41b81b10baa361c2a689370b961cbc1c6820b1ac62bbc77d84491da61e1476f87790fae205455585c3084e37142f3847101b214e40b640d5828e03545cb406f8dca10ec1c5849b0e0609447c483bb00de1c4206ac6e508761c9435586a501a9051e2cc8b9281ab1b3c0c9871100521a2458b408d809a0354577808d0e622e1a06ac0d5028e01d206ac075009a0354051c1b11ea2192c37489df1dea089c05185d5030a153410540d5809a2bbc06a8f5b011903560268aef00ea03545c98b4906f60b7c0d486e5055e09244be817504fa036434e8517061e1e9c5be90d11d5105b61aa816c811b2e1c555801713c900f62e68edf21a23b4c12c8f23011a074c01e424d8b861704553407580ea2dd208bc441013101d68458f5b00e900f601e800680eb293c026807515de045c55582110b4216ac5c180c516fd08962d081fc822f045c1088aaa83f3169c5c9407588723154614824d00ea378435285150a2e089414686cf097609da08bca450b4e2e02026c117009a19445c34117822e01343288ba0822f045c05681f8852716645e9421d910e2ee20fcc651022e0134351829305be07e439782b90d8a08744fc41f985be0a4c4fc84550b962d8c172917f1e5e07e43bb85390a762ee442c8bcd110e0b9e0a2800c8527194477c8ac883f311541c59185195e1c7c08286f105421ca44308338822f07e4026811712c629bc56482e720aa07862d38bd2822f07e47ad811680bf0d6402f4117809a078408b421d85ca1a741484117843a045c3778f05132e2d8a08bc117043b177c845802e83eb166453c41178b96177411c85bf0aaa045c29c85431e5e26aa0f0c2391cfe00240f08b6b0b4e422439b8a3a83c3078450190890b4e1cdc4d241e18b963cbc29c84550b9645fc1518234809b07845ba804d015a07d40f0804d22ce284414985a1156107d639884470526078402681290bba151c29a86b1043a04a42a3807f0616102c0fa421d884e087452a859914ad0a4e02685db02520a4a146c28d0b4206962d38b8e830b1e6c0d281850ae50a365248599149503063d480c083cf0d5c55141e183f20132056ccf30252177412a81e103ce151c29880770a6a02b47bb421d8b96241c16b821d12e907f673f800c83572dac0998ad4809b07f402681ab13da1b940c385991406) (ReplayFast.packedGroup 6 0x6340708bb0831b167c0488ba6827f016c09f80e115b104fe2cf8091159d001e3eb87d9032e063476f87791da609646e28d39000d04e60d781390de204fc1a780d91e522172065c0cb14ee2c220bdc05b00ba05ec065c59f019505ee0708b088227154c01440dba12e12e401c40cb81222c0202dc05b17a616942cc8bd7013e2f32033cedf10b200f606590e4801f109c22485cd0db206643bb80970ac63b7c01e8ed304b216641af8067001e1ed2009c0a5084e170c22485cd04660a0c1ab80970fae158c1228edf10b209cc0cb818d01b63b4c12c87290b02044c009904a814b08cc05280b9884e086401e87d6816b0fbc0cf405b8172016c0ed818f16d6170c22485cd00e61b640cc85a50ef2158c40b83550bce14e45888b67016a05ea0c7c20d0172016c0ed81ff084e1124119813d043a063c5c9421d9306109c2e184490b9a0cac10e87d70fb23b7c3bc8ed304b2090c15d8244843b11245c5821906aa2cec5e0821b950e106439e41ff8b8611242e6813d0db206642cc85a50eee1de42b18edf0fb2205c1ab8ed304b208642f380670a7e1fec007c7670ee2003a0edc073175a16942cc8073174e027c5d8417b8d1e05ea02dc05b153a16642d28a9f013e2a6a02dcad5017207fc0ed8423089217342e085990bce14e402d819d043611c202dc5990892173402d821b8fae216439586b11b2e2b6202dc44904322e2c548805b093a0d5405a82ab15e1076e2248815103a3b7c3ef8ed304322e2c0e381da83ff01cc55785990b4a2ac404f8aac817301740398af3040a2c1436c85a50ef21f6457481ff04322b8457c80b91601081602e8a88831f0a0c1ab82e50fae1f642b187cb0f520e7c0c742018896158c0cc8b0482db05b457741ff85062bba093c547024d076e0ce8a91063e12720ebc0d903b9070e0e1823b20d104e6656845f04d2008a079c2050472176c0f585510b1e411c7f3407f81761a3c16e8f3b0a1501b6240851100fd017609c85dd04721b8c2df81af0aaa03cc02e806d03ae102c03f41d79dca102c20a84810a2a035a046c08d154906be0d78f12837b265c5eb41ab859e2e0a059c42303b5024605b80b3093e153c17f86ab012104e608a81ff040204e44e68267037a172c0d58b5d170245fc79784550eee14e429d8859028a2f220dec20104ce01342158139139a08c40ff80ad13c2276c4fb845505060b9405287d90e8a27c41c08461123504e610081ff0272099c0de8651009a10ac2e18b8116ba172c22a82e522fe0a9c3bb8381070621645da872903d2118488041bd84ce0134100823103fe02b44f08a05037a276a09cc2010b8607fc0568467084e00342e4821b009a04e4225813303ce2d145aa805506b607a423087d70ac63a241308859031214ec097834f04522d94378826900f904e610d804d0402109c11881ff015a278422589db05060d5c17281390fae1f2c0f48461230a1ebc0eb421b840207fc039821b02662d340f38cc316a9086e0ff80ad00e627ac0f38cc313e1080656a81ff815a17040ff82010b9601d436c87770ef2216440b85990bce169429c8267040a27340f5821b096a05142c9870304b9086e4e68bcc840307fc056846704ce01340cc844b05be158a0ffc1ff040227345644201815a19442cc800c83ff172c133804d0896108c23380ad13762a4c23887d710b2166400685c10e8214e40a2805a83cf221c76d821883b70fbc18c41bd904e04e64f8813904e906ce5ae82a5176906760f38aaa814716ac2cf8a6a80eb099c0264073873201cc0008021211606740518579009a01d40b6824b1ea2437413e869d064a2bf20cec39900e6028c0268ae88147008477c839900e60004010908b014606cc2e185c1037a06742a68184837b2a742a68fb9152d06ce1cc8073000200842cc81b3037a153456a41bd83660e640398001211606f42cc80a3033b0e64039807508a600042e48021049e08040ce81c704ae3b7c3c587d710c60a0c10e41b3873201cc0008075211606f42cc8021036615344be81891d021de43ec828317a506ce0de842d073201cc00080752116166417280a30dca114c11980210b9206cc1008937033a0e040e38ddd04ad06ce21682e508a606cc1ab82830ac61f640c487a904a20efa0dec39900e600042cc8021037a15345b541bd873201cc000859f0042086c6eb8fb916a5028e1cc8073000215e48458021009a028c2cc81ff0dca01d410682df06f6389471785f9108a1f240de83c507ed06f61278453037a10b417481da83ff07fc4ed80171539094613e818e837b06f4633419d816a4642039c02100e6099c05140e7804a2722039c0211df2099c0738ae901ce2a8c010819d01ce01cc5b6821b8b323ee45aa41ff96ba16645af40738042067407390f916c607fc5ac85cd0b86179c29c84270dca0cac01e87771daa37140c480d9077e01cc6e141ff889200842e68815102e3b7c3bc825718a63b52073c26701ce07fc10d824b960a1664584421b80e62c020ffc5a5160906ce7dc8bb481cf039c010819d093a3ee456c807300b5039e0d9832b004206740ff80e7178107fe010819d065616642d280e703fd067621d819d12f907fe5e280731779039e2e18449084a08cc01e87770fae3cac740919f08e20bec0c4869107021f4c20488650f1625741e78ed2807b170c00b8449007a)) (q (ReplayFast.packedGroup 6 0x44c4cb85a122ce01bc03e811314ca29e43d2830280fb287c2ce8ad480df1cbc08991170e5e044c88291670af2048c026899700de0b4403e859b174d048e3288a91132e2b8459d8cf9164d047e2d08a6e82271cc4089411d8af2092a089c11317721cbc0a082928227459c5648231170e1cbc226811315fa0ab43c2859917a6361c0918ba119662d8a089c72f1022102c8a2829282070f9c1f4840d0562019207dcf5b174101b611c857902521774133881104aa062c0f985e90b7e102c307806d02b100760108165003a28e2075c0f9000d03a65e9859917ad00d622b8edf10b200d412c915513aa0c12068c0ad01a1039e1ab832481b704940ba40d58476088a067c16516e502e617b8006816f0834010407b873201ea000c3990001027e11c825a80ff0d5c07d402b9512272429d81c4800f001c4cb80d516d6027c06780d50b82036c05c800700e6307422d802b00fe02dc07382130a762d9a073c5a5168502de2d289d88057001c60e8443086a124439b802b15161b6406587771c8216940e390d1045602dc5a940db81aa017457440d581aa027c06740d581b6001c06a805d160a17340748ad501ae039a074c0d501b601745828ad522fe1ddc0338be281cf3cbc29d8bda81b7035404f8a0281ab035404f800700e601fa06bc737086a000c5c287230d4a1a1c101407f80fe1cdc21a8c1d0922182c22d80bb1e421a3c768828905ba3384160407f8e6e10d40298f1922964504248860b08b6145c03f40d5813e033c039805d013e16945d385991402035458085cd159e0b1436c40d5959a053457f85cd1e5d033e003873700e6014c0ef40afa25a0164116409f813e451c003409f813e001c0158b3a813f169404f80af000e30740158443166a0c840e38a910197173480186d8813f001c02e809e815f001c039802b1639027e0158ae080fb0c4405b8ce1045605fc105405b81d608aa01ec103007901261bf834c807b1114236401d814a0a0a003c01d007a001c220913f17a616942cc8bcd001a12d40aa85d9048e164c032870700850076003913f00ba012403e8ae900e6016c76f878b0fae218c00e842316a100768cf801d07de02e202dc00700ba00f4024807d15d211242e68cd304b2041402d80af0019016e04f805b0d4a1ae45a185a5168902be2cc8b6a803b1124238835504f22c4400e8b5880fb012401e89dc8093012422485cd007a001c220913f00fa0ccc3eb8edf1da609640e38105015e00342ec805b048e027c021822f0d4a019409687070a3e055c2c940af8666029603387d680fb001c89f8441007a01f400681550bb2016c1238043045e1a940328707013b310c2c9812d097e03f428f407d800e44fc01e85991405012601e800700ba44fc4e4807d009214e429d8b010b96112c07387d7051e092a03ed13f1609016e11b85d902aa091c2df80430aae05c2024c05d007a0a7c4e4403d807a001a020c0d7013a05aa01ec9c1081e458c0cd870101ee216c2a3912f04fe01f40204007809200f4003810500ba01cc5b18afd17420c4c5e980e100b62f5c0d88b870b3e04dc0988bcd00721b8c62640978a8e035202dc1250242151c01c809680932b2401ec0a500b600f42e68007020a112412c8edf0fae1e143bc8ed5031208b42138471002e01cc16f89d313da02bc36c82190092280c05089f2814b0174574805b007a170c02e844b0ad2272202dc03d000e016c2e68105089209643c28edf0fae1e2c09580a50b9a041422482590f0a1de42e1878301721b6476a81890a722dac04bc0d50aaa025a05cc07316a102962e187791b8a112421384711e223b54118828305f605941ce84088143078c0be405b807a001c02e812b02da0174039844b0ac6062457980cb040100f6003810500e600f410285cd0892096476f878b0fae218c02d89b1152a108c10c8471152e0d54549801d0341016e2248425066626bc1418b8b233e26d44d9835507de00744db403d840a173400381050892096476f87d700e62ad421184710256067200ed1550d620282009c85d0f0a00f2003c00716c6004c2e1800700b600742e689f922f23cbc3bb85390a763b7c5e6809f001a16641568bd31772320c06d8140803b001c02e8afc80272b24003c01d000e0174099801715d1001e05c801d00b6277403989ed014a001c1aa82df13a6086c4f940078892173421385c30462158c2388013000d02e602e805b13910076551805b019e081405c83330fae3b7c76988590b9a10941b9834f10b2455435881c700b6160400680e10bb2365c8bd8247049a272c179855700521b843558725081a102c207891b1e8a312c00e822a81b71c640a840b986661f5c76f8ed310b20d7421284490b9a09b429c853b159e02e41a740cf80b626ea05cc58105cd01e61c3819480b701e402d80b901c22f5a05cc59f01222f3204bc6e30ae501e602d817b0172044c03c8b49084e170c04b8dc501b2049a03cc05b02f602e4089807300f202045cb8013176101e62cf818d0a8e047405b849f18ca052c28380e900f2033c06d411d80262e32089caab15460a0c3eb8edf1da621640c1834f0b022b6205cc13f02f6016c089811f031e170c1958547023a02e437181391789044e0c7859f023e151c0cb80b7093e052c17f85070d561a9408980da832f170c19580b90dc604e45de418f80e6) (ReplayFast.packedGroup 6 0x4e0008012801f026c007807d00022bbc2e580911512170c3a58ae906b20b94797802b01ba074c29c80bd1601024604d800f00fa2bbc2208ed915d20d640a88997160214ec048409b801e000404d80a9823a061a04dc00701350266211805480fb2724007c00f00e700043518072801f0004007807d030e001c5278099172e00142d58b8c8133003c000807d030e001c0fc8a4e80fb16645c980010b4201f4527409188820dec1834083865a2b9a007c091001e137c3c58863000202640878c190de202bc8aa86b1015a15440008c190de2020c73f82210a4a30b2048c00f09be1e2c431800122aa1ac40878c190de2026405780910b3e1684054854314e902be2e084df00023b7c3eb87890f621e140878453046606145d68ed916d60d64172833315da0a9419c8bd307022f04150845907c9026600784df0f16218c00091550d62043c60c86f1042614e429d8099012202a429c80ad0107176473f8d97010608f409d40ad932e0032054c5a114ea1b8c24f87c70ade16e42a040998002084c29c84df0f16218c22985cd013208d405480ad0b4e05145f140ad8002051453e40a98b32168453c40998002001c0c380090b32000476c890f15aa005c074405f846e017a048c00100f9003e00789ec80fb1d2c003400f801e00040c38007140a00044d6807d1f9e16ac500407d84d626b2007c0010b4226b405c8007121e1d2c76c89f91406003c4dd406f86ba2ba2034c0010232001a02dc00100b500660ee80d9003101964d6835d1485017e73f815280b73b640034027830e001a000c7310002009c07d4001a1160004328802715e5000639785490e5e0004013843517222c72000c05b00be009c00082d10b4a2e9c09180d702a5017e02d805300021cbc03780c680b7016c013816509be1e143bc8027156a45fc5a8405b804e00044f640418042268a013c72f0082009c2a482b8804f009c02d872f0882451405680410b4e0b0a02dc05b0082009c16184290e5e01f42e181911f021dec3de805f06ba030c1fa840508060a4449883ac80bf010401382c300be169c056405f8082009c161807d1f021ddc76f800100b61cbc3d691450d3a104402f8b8700ca099c10b40658c3607f2013c04100ca085c397802700fa45dc8b2811b03f6066c11c85dd00d203246ba40278122016c0208065042e10a42e1917f0ef61ef4398802717720e0c22882a705ca2e1c0208bb907061cbc05480ad033216945e68cfb0da20ebc02080a9015a16945e6872f0d1e1c4c6cc8b8501321a9448e8203037102a602080010e5e1b8c0798cfb02490266231804100021cbc3d680ad0b4a16645e6800d017624746c0833d0131009e048804100ca085c0f4846100821cbc0a08103015a1c0c2cc802680cb1cbc054844122ee450431f80910e620104397914500021a9403286890526080c00640ad80821cc45e940a980b6010403e917f0eee3b7c05485a501221cc48728bcd017606b2054c05b008201f48bf87771dbe137c39780910e6243348728b8717a604140e39145149a102c207822b05aa0b341a4409180821cc4596405b808200040a4404180b6265c020890f0529016e0548041815e265c02d8cdf013602c42d384350e5e02445c880af22821a9402091770c7e08fc4cb80ad172502c6020805b086a1cbc0588b91149e02bc547914122ee18fc11f86a5145602b658787b3015902c602d8a34815f02c44cb872f015e3e9414a84350e5e02c4391869d132e01040578b910b4e2b5402f8b92816310d439780af1722016c7d28041143e290c527805f0d3a1c8a057c091121e2c42054c05b0e5e1524521409185ee10d4000872f0c1501064cb805b0082169c00089ac80b70e64000872f012243e4054865100b610d4397890f0e462e143528aab1512137c3c487b1154602b6087845508520d64172892307020e0c24e833908b200fc84240a98ca2265c21a80010e5e243c0018723170a1a940548b6b0b322db40c98b1b0e260de4333847b0b26110c0e380cb15c102a621a872f0e461a744cb805b00be2e4c2cc85a5171a035c5cb405b80020e64397805b0123452c063914103f6116c18d864300df069c1bc405b800226ec32889c9132e010402d81c70002265c02080030b32091c502405b82de1b62020ca0300030244397910500820244037872f018e0dac0008b1c808302443979115086a01041cc8549170a0a644cb9147037e2c5c54882310b8610ac23e844300b63e446d58da50eee0e6c3e582e51621016e0c88199145d01060488997086a02b439780c7183a194420a844300b6000c39180d70dfe1c4c3338593038e07940f78077008202bc4488ae11522032c59740418152059c0ae804080b707ec78c80e502c2016a056c09100de1cbc17640918e6203ec04880ad0586151c06d85d9045e01dc28d849301be0782056c0910e5e2e148b3807d015a036c2ec80e1042e172c1178bd300ee1b641b687770d4a3b7c0c981130b22091c0584113838e07c412b844f17710246013806f8e5e01bc88a916700fa0244010811305863e043bb8edf00de049c78a80d1042d049e8b38091004201f408982c31f021ddc76f806f0c36034457e41138e622e82048c11301221cc4092c59f1799044e398829280fb1cc4564406f80de01ec089807d0247296c2ce82d080fb044c21a872f21f6))) (q (q (ReplayFast.packedGroup 6 0x2c0048a1b143216940a740258b420092018c00908be002c018800f030e00348c38703000a00d42a88a770dc600e674a856f198e01647f39031037616ec1458180806b002c00080350b4e16ac12f8a8315960a043eb4035801600044ce8a0d1412286419985c10b4a1f5c0ad8a170a720752002ca150b4e16ac0028ac28063002c2d08a1f0b3e16640058001000e2b5421f86e3090205cc353803f0552057c567402f8012002c0688a84802b00bc55d8015158900be0e88479156d00a63718859069e1bc415480090002172c48386b105e6112c22f8d6b052e04140e38f0f056e00a4375840d19d9009e00585a715a10096005809a8047002c07183f50601006e21a800908b60004003836308fd002e8b3800b046e39fc011400ba2ce002c00d8023801616840a940218012177c01a802e803702dc10680828017002c02a805b004200c409e80010036296c53281e700bd002e0048031027a008c02a844b00b60084000806500162e2c013847080170024220801b09021a9437586e3007e0aa401482b7036a00c409e802300aa112c23385cb00021f5c42c872b0d6202540d1800b004a3c640a980ed01fa09bc26185928017002c0228048804b00e42bc84410036016c0a880c48037016c02a8009006204f4011844b0b96000400d85390a76290c53c8a75004a1f5c42c8599028a054a00dc05b00aa0024018813d00460194010801b147210cc52a401b80b601540048031027a008c032801b0b8229e2005c00b00e245aa02ac05b088200245378737057d01360608a2080730004052401982e6006201ac1a914d100c68b38034805b0004075859f017e29d2013c4231471008e07880cc8033333c175843d046e117c06a8f6f107600c403082b5026e0222007c001000e03ac0c34009803200244cb802c8013009c00c8009001e013411c80391cfe16840008b831552112c0114039803200b600481f8804f0064007802d19be08e4112800f003200b4013815302c6002414e40278b42006600c8651001d006600c8009001e00e4013874b0002017451b8a0f02662912013c13d0012000452780270012051a01cc009001e00e403689e4807300240078001007203ac0948309149500e60048001004e268200cc009001e01a452740098012265c00c4009801e002400c8cdf009a00e40c280010b9616842d385ab041a11542f3826317b62f8c29c82a31f0100e600780090032337c106804d102e1de47c082628033003c00c813d001208e41128009041a006409e84550b96003c02680010b4e168411a800d030e150c8c3814504f60dec42e886518f21f7c12f81b2800b001456040198012003c11c80190f4a16841718a048033002422a800f009a08e400080190b8616840e085a717ae39fc5e940198032003c0048455009a00044dd818b0d620b5c43287df04be2b2200cc009001e08e4016801905c6054a00cc5a10013003c328803900120064000800f009a02643ec877906b6172c02a8455143e170c2b48e8903ba1b6429c853b01b229e4632851d0d5e28f200cca6f001300e402a813d0002001c0c3800f009a01dc04c87d90ef21664000800700121d2c00785dd009a08e40c2801915a901de09e80478002001c0c3874b052500e601c85cb001e01340008047084626b4036818b0d62241c1f78a7d230e2992023c9a500da04a41848a6a807300040758007030e003c02689f903ce27cc8c28135025e166450186e3014200e41168047009e15da02ac00f19be003c0348077027a11542e5804d0472000404081531cfe01ec21180550fae216439586b102d2401c53c4081801e01a4040859f14ea11040a84081801e01a40fa407b80d229ba03bc00f005a00d602d89ac8047170c0e0401386f636a2007c0350046004c0078079040d00d60118013010d008e009800f000203ac5154013802605942e68001004600d42e182110b423e043bc88170b4e179c16381aa806b003c0098023006a15740b2800100f201dc5548479011901de00780790046004c8a38b9702ca000423c8b86806b168455581170349008e009800f000203ac527401d80f2286a009c00f006a008c00e80130116000410881bc803b004c00080eb011629f2009c0010b4203ac03d80f9002600744cb8a50802700042e180130ef2168407581dd01b231942cf8a748047024400085c301d601ec2a38081041e06dc06d85d906121de41178121182a01dc01191730b4e16ac2518ba28103000407585df14fa036c2ec8309045e048403b802322e6128c80e4035806a003c04b80ad001e2b6403cc08100f239fa056c097000203ac03d809b156a265c23c8ac8812f0004075809701362b642ec80db061208bc0908077004645cc2d385ab09462b2a04dc00101d6287a04bc5a1143d022e73f830900f308ec04b4035801e02b4057800101d601ec01a808b01ee08dc1b68e7f0d3a2ec476c84530b9a08cc000842305b20fd43ec8297120e35ac4c68b6d0396072435a86b30222039c03c8aec81170004075807b08f21efc76f87d705063b645a84035800203dc8a380eb0136151c7dc85cd0002319411b8e7f1db20a1452d8453084611c404580350fad02be11b80af1cfe451c5eb40af8b4200048a380eb14dd02b600780910136045c107409b800203ac08b8a7c81231684000807d81d607d2015c5a11441) (ReplayFast.packedGroup 6 0x74211844b006e0fd42c187d70fb221641338009002a00040a985cf120e44d4378801b07ca0e040178ed906f500be65f8286803732e40318cdf0006112c038800f002e007401b85830fae216413380090002054c2e791350de60fd421189070d6a1acc00a87af00ba0a8476c803306f6014c172807f1d0a0ce4084810d0329004e106802b00c2007c0078191002600c400d802f003e07b200dc01b001d00c6009808f00c20134011802b003e003c0c8800307ea36ac2ce805900ae014471a8dff1aa60374600402f842a374a011c46700d1004e00f800f00c2004c00dc3f500d1004e015801f001e0644106804d1b56344c0258fc71ba6073c083804880030004009807100de176c15e401382860006035807100de08e400d802f006a39fc03081bf00021cbc03a8267230e00c402d8423002a00f407a8012803701ac032801b00e2008c037823901fe03bc73f8265007606fc10f402380d60184037918704ce01c411c872f0046010c0678055007e39fc22383f3110a0102011c01b00e201bc11c8e7f037e461c21f8f050d5e318c28f806d009e1c3401282090046011c1f78038803701ac038806f0bb608e402280dd00350116035807100de176c11c80770037011402f81911ec601840df873704ce006c009c06b027a099c009407780de00dc216806b00e20184007872f032209043bc87d905b601a203ac06500d7008403540738042005a031c02100c501c6010801f002d01be0f591830456089c025809e80db44b47788724802f005c39a85f1002d01ae0ec801680d31cd439b800280cf073412940658e6e0182031c72f00c2005a007c7c1001d0006000868c80c30004085405f8002290202ec0011329016e0008abc80ab00045cd404d80022f9a024c0011615011e0008a6c808b00045a7404380022962020c001175500fe0008b9e807300045314037800229fa01ac001143900ce0008b6e80630004563402f80022aca016c001168100ae0008ada805300045f2402780022f1a012c00117bd007e000801e8047344c2778e3a8043000401b40118b8a0042002c01d000200140a981d9140d0076002815303b2000400281530216055419d85d9048e08bc02187070e2e027200dc001193d00560008cb6800b3be400285f10e6a00160008bb3002a43e400240158006001400a801d0202000400b810b0e5e006c03780b315ed006e000801a803b0004002806b1616000400180150037005c085872f0846173c05a8bc6802b0004001800500c6005400b8b0b00330004085872f089600cc3eb833316dd005e0008a06802b0064002c7c1000a3be4007c0011765002e2e88372800b045400287c1001300045cc40058f8200040028b0b0002173c2118a070002042c3978372800b001439c8005000f00040bb40058f82000e5ec800180e6001c00480d10016001400180090002001c0bc8b51085a0054007854700f206dc6998bac802b003c2d080150006169c4cb8ba8802b000c0078af3000a000400182111741003e0018001000e03ac52d4007800e265c0074007800a003c0018007002a005c0998ba0800f0004003874b001d005e3a58b50802b000c000804113ce084403a89c2801f000c5d680030b4e16640078a5a8017000c57940058006002c55a4003800a1cdc0048435172200544cb801705a6006c00187210da200747c085a70ef61ef40fb8b20803b00242ef901d0d7605a200dc5df0155005e0048005086a1cdc5c88997002a002c50585a71519005600d8005800a005c0108023002a00fc03c800101d6011200ac005002e0084011800101d6002c013801d00f2002c0008015005d008e00080eb001616842cc81e7142600b452f4021802e0014011802100f2000407580a31796153c0538b288047000407585a100da013200bc0050002005c22580250056061c00680230b8607040148a77031200e2011c017000a009421180230fae21641a786f1001600ac006818700621b8c2a88cc71cf900c60048267006900ae01280010b42079c53240258002001c007859903ce1d2c5e04017800a011c06986e3002e003474a824914dd005e00480010b42099c0264005800a005c012802b009200b62e1800108960704075806d1456170c000844b0382019c018802c809301e401fc5c30002112c0e080eb14f900ae01280050002112c00b80eb005600fc022c2350352002201fc5c30002070453e402b8b86000422581c100f9009600b8005004200942d0807917ad009600080eb004a000407585c300da167c0158a6700ce02fc018c77703ad009603c8a6a804300040758020802f001421585c30002005c012844b038200a4371803100ca00fc2b18b03001900fe2bc844b00120004032856308e206243eb8067189a099c0624031800a005c012874b0053170c000844b038200a40188199007301942b14031935204cc51f402983ea061a012c0170012117c00580d30dc6047c00687030aa200e453b4017800a000400380250e9600240008007001e16645018017198602a2012c001000e003c2cf843f004a120437181730d4e00fc154815f17990096149800e800b002c0048001006203ac01280270dc60014211801d0b56097c1fa87d7005201146a58e95150101160058009010a2a12002c0051589009e004800b008a169c2d5802703522b2a022c00101d6)) (q (ReplayFast.packedGroup 3 0x744000804c801b01c4007400b800a009c005804d0042005c030872f110e21943ef800700c21cbc00280270006007c10c800e8017008400b80610bb2008c00b801f001e01843978005004e000c00e83ef0056004463f8f63005100160108017000e000c009804900c601c40078423000a013400580090032242c0164005804201c400680050bb216cc18b8fb50096070a006c071001e018c0038003002601242248037004211e400683f518fe006c01587030029006e1fa88851cfe00a200ac037012600a42d482cb18860092009c013104e00da009c0151972005c8c38012802b32e400b846100c601c40078cdf0006) (q (ReplayFast.packedGroup 2 0x3c0048001002e000c03181d10aea0132001c049001a000c211800b006e001401380630da90006006800308460014013800b006e018439780010daa0122000c00b006e0014013800d00c21cbc000400f801a000c0028027001600dc008800f009100460068005004e002c01b806706b601ca007c0630003) (ReplayFast.packedGroup 0 0x3e08007001a002c01b8005004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30749 : (runProg 6 (evenMask 217) (s30749,get4 s30749 0) p30749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h63 h80 h92 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s30749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z559,(R (R Z4864 u56 56) u120 120),Z559,Z559⟩,⟨(R u29 Z1470 29),Z6014,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2499 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z901,Z5063,Z901,Z901⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z6310 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7492,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4262 u20 20),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1107,(R (R Z5273 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1860,Z6729,Z1860,Z1860⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z440 65),Z4656,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,Z5535,Z1254,Z1254⟩,⟨(R u44 Z2199 44),(R (R Z7072 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z593,Z4926,Z593,Z593⟩,⟨Z1500,Z6082,Z1500,Z1500⟩,⟨Z2522,(R (R Z7421 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z174,Z4074,Z174,Z174⟩,⟨Z936,Z5097,Z936,Z936⟩,⟨(R u102 Z1750 102),Z6378,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z7577,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4354 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1143,(R Z5356 u20 20),Z1143,Z1143⟩,⟨(R u103 Z2008 103),Z6805,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨Z491,Z4737,Z491,Z491⟩,⟨Z1316,(R (R Z5604 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u44 Z2249 44),(R (R Z7173 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3845,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z692 u16 16),Z4961,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6154,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2554 113),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z4122,Z190,Z190⟩,⟨Z988,Z5138,Z988,Z988⟩,⟨(R u103 Z1810 103),Z6454,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2902 49),Z7756,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z356,Z4442,Z356,Z356⟩,⟨Z1182,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1182,Z1182⟩,⟨(R (R Z2055 u39 39) u56 56),Z6900,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3320⟩,⟨⟨Z509,Z4770,Z509,Z509⟩,⟨Z1358,(R (R Z5689 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u45 Z2330 45),Z7212,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z771 u80 80),Z4996,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z6246,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4207,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1041 u92 92),(R (R (R Z5204 u20 20) u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1831,Z6558,Z1831,Z1831⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z391,Z4527,Z391,Z391⟩,⟨Z1228,Z5459,Z1228,Z1228⟩,⟨(R u44 Z2151 44),(R Z6948 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3373⟩,⟨⟨Z539,Z4819,Z539,Z539⟩,⟨Z1406,Z5838,Z1406,Z1406⟩,⟨(R u44 Z2440 44),Z7310,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3730,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z563,Z4904,Z563,Z563⟩,⟨(R (R u29 Z1483 29) u61 61),Z6030,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2507 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z141,(R (R Z4034 u56 56) u120 120),Z141,Z141⟩,⟨(R Z907 u20 20),(R (R Z5069 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6330 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2663 124),(R Z7512 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z303,(R Z4294 u20 20),Z303,Z303⟩,⟨Z1114,(R (R Z5299 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1867,(R (R Z6749 u16 16) u80 80),Z1867,Z1867⟩,(R u124 Z3080 124)⟩,⟨⟨Z459,(R (R Z4660 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1273 29),Z5544,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2232,(R (R Z7078 u16 16) u80 80),Z2232,Z2232⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z615 u92 92) u108 108),Z4932,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1505 29),Z6102,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R (R Z7425 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z4082,Z178,Z178⟩,⟨Z962,Z5109,Z962,Z962⟩,⟨Z1765,Z6398,Z1765,Z1765⟩,⟨(R u102 Z2770 102),(R Z7633 u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u103 Z335 103),Z4382,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1147,(R Z5367 u20 20),Z1147,Z1147⟩,⟨(R u103 Z2020 103),(R Z6838 u92 92),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z497,Z4744,Z497,Z497⟩,⟨Z1327,Z5632,Z1327,Z1327⟩,⟨(R u44 Z2257 44),(R (R Z7190 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4972,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1556 29),Z6178,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z4142,Z194,Z194⟩,⟨Z1021,(R (R Z5144 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1819,Z6474,Z1819,Z1819⟩,⟨(R u113 Z2928 113),Z7814,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z363,(R (R Z4455 u56 56) u120 120),Z363,Z363⟩,⟨Z1195,(R (R Z5427 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u103 Z2061 103),Z6918,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3325⟩,⟨⟨Z513,(R (R Z4780 u56 56) u120 120),Z513,Z513⟩,⟨Z1365,Z5710,Z1365,Z1365⟩,⟨(R u45 Z2383 45),Z7271,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z776,Z5005,Z776,Z776⟩,⟨Z1624,Z6262,Z1624,Z1624⟩,⟨(R u113 Z2605 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4215,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u29 Z1051 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1835 44),Z6578,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z400 u80 80),Z4536,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1233,Z5488,Z1233,Z1233⟩,⟨Z2170,Z6970,Z2170,Z2170⟩,Z3385⟩,⟨⟨Z544,Z4828,Z544,Z544⟩,⟨(R Z1410 u92 92),Z5954,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2469,Z7318,Z2469,Z2469⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u44 Z569 44),Z4908,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1487 93),Z6046,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z162 u20 20),Z4052,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z922,(R (R (R Z5084 u20 20) u56 56) u120 120),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6341 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2677 u120 120),(R Z7520 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z314,Z4314,Z314,Z314⟩,⟨Z1119,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1119,Z1119⟩,⟨(R u102 Z1962 102),(R (R Z6781 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z471,(R (R Z4679 u56 56) u120 120),Z471,Z471⟩,⟨(R u93 Z1292 93),Z5567,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2238 u108 108),Z7082,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4946 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z6118,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z4096,Z182,Z182⟩,⟨Z971,Z5121,Z971,Z971⟩,⟨Z1789,Z6414,Z1789,Z1789⟩,⟨Z2787,Z7651,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z342 103),Z4404,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1158,(R Z5376 u20 20),Z1158,Z1158⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6848,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R u63 Z3274 63)⟩,⟨⟨Z501,Z4753,Z501,Z501⟩,⟨Z1341,(R (R Z5639 u56 56) u120 120),Z1341,Z1341⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z7196 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z724,Z4980,Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6194,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2577 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4170,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1028,Z5172,Z1028,Z1028⟩,⟨(R u44 Z1823 44),(R Z6498 u92 92),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2946⟩,⟨⟨Z372,Z4494,Z372,Z372⟩,⟨Z1199,(R (R Z5439 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u109 Z2110 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3339⟩,⟨⟨Z522,(R Z4793 u20 20),Z522,Z522⟩,⟨Z1374,Z5733,Z1374,Z1374⟩,⟨(R u45 Z2395 45),(R (R Z7295 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3988 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5014,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1630 u16 16),Z6290,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2615 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z285,Z4231,Z285,Z285⟩,⟨(R u93 Z1082 93),Z5242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z6618,Z1845,Z1845⟩,Z2999⟩,⟨⟨(R Z404 u80 80),Z4563,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1241,Z5514,Z1241,Z1241⟩,⟨(R (R Z2184 u108 108) u110 110),Z7030,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3422⟩,⟨⟨Z548,Z4842,Z548,Z548⟩,⟨Z1416,(R (R Z5970 u16 16) u80 80),Z1416,Z1416⟩,⟨(R (R Z2485 u80 80) u110 110),Z7342,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z579,Z4914,Z579,Z579⟩,⟨(R u93 Z1493 93),Z6062,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4062,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z931,Z5091,Z931,Z931⟩,⟨(R Z1735 u38 38),Z6354,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2720 113),Z7533,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4326,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1134,(R Z5342 u20 20),Z1134,Z1134⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R Z6785 u16 16) u80 80),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,(R u126 Z3199 126)⟩,⟨⟨Z478,(R (R Z4695 u56 56) u120 120),Z478,Z478⟩,⟨Z1307,(R (R Z5577 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u44 Z2243 44),Z7093,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4953,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z6134,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z186,Z4104,Z186,Z186⟩,⟨Z983,Z5131,Z983,Z983⟩,⟨(R u103 Z1798 103),Z6438,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u103 Z2829 103),(R Z7696 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4408 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1169,(R Z5398 u20 20),Z1169,Z1169⟩,⟨Z2030,Z6862,Z2030,Z2030⟩,(R u124 Z3309 124)⟩,⟨⟨Z505,Z4758,Z505,Z505⟩,⟨(R Z1354 u92 92),(R (R Z5659 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2318 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z748 u16 16),Z4986,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),Z6218,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,(R Z4190 u20 20),Z247,Z247⟩,⟨(R Z1037 u92 92),(R (R Z5179 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u44 Z1827 44),Z6534,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z382,Z4514,Z382,Z382⟩,⟨Z1204,(R (R Z5450 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u109 Z2122 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3355⟩,⟨⟨Z530,Z4803,Z530,Z530⟩,⟨Z1381,(R (R Z5743 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7303 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5038 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z6301 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2628,(R (R Z7487 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4240 u56 56) u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1096,(R (R Z5254 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1851,Z6662,Z1851,Z1851⟩,(R Z3023 u60 60)⟩,⟨⟨(R u1 Z414 1),(R (R Z4576 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1250 u120 120),Z5522,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2189,(R (R Z7068 u16 16) u80 80),Z2189,Z2189⟩,Z3452⟩,⟨⟨Z555,(R (R Z4855 u56 56) u120 120),Z555,Z555⟩,⟨(R (R Z1438 u20 20) u60 60),Z5990,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u49 Z2492 49),Z7396,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z560,(R (R Z4885 u56 56) u120 120),Z560,Z560⟩,⟨(R u29 Z1473 29),Z6018,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2502 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z904 u20 20),Z5066,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z6314 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7495,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z294,(R Z4266 u20 20),Z294,Z294⟩,⟨Z1108,Z5293,Z1108,Z1108⟩,⟨Z1863,Z6730,Z1863,Z1863⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z4657 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5536,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R (R Z7073 u16 16) u80 80),Z2209,Z2209⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z612 u80 80) u92 92),Z4927,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1501 29),Z6086,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z175,Z4075,Z175,Z175⟩,⟨(R Z957 u20 20),(R (R Z5098 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u102 Z1751 102),Z6382,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),Z7596,(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z332,(R (R Z4356 u56 56) u120 120),Z332,Z332⟩,⟨Z1144,(R Z5357 u20 20),Z1144,Z1144⟩,⟨(R u103 Z2009 103),Z6817,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z492,Z4738,Z492,Z492⟩,⟨Z1321,Z5610,Z1321,Z1321⟩,⟨(R u44 Z2251 44),Z7174,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z694 u16 16),(R (R Z4962 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,Z6162,Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z191,(R Z4126 u20 20),Z191,Z191⟩,⟨Z1016,Z5141,Z1016,Z1016⟩,⟨Z1811,Z6458,Z1811,Z1811⟩,⟨(R u49 Z2907 49),Z7767,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z357,Z4443,Z357,Z357⟩,⟨Z1183,Z5421,Z1183,Z1183⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z6902 u16 16) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,Z3321⟩,⟨⟨Z510,Z4771,Z510,Z510⟩,⟨(R Z1359 u92 92),Z5693,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2333 45),Z7213,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z772 u80 80),Z4997,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),(R Z6250 u92 92),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4210,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1042,Z5208,Z1042,Z1042⟩,⟨(R u44 Z1832 44),Z6562,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z392,Z4528,Z392,Z392⟩,⟨Z1229,(R (R Z5460 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u44 Z2152 44),Z6949,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3375⟩,⟨⟨Z541,Z4820,Z541,Z541⟩,⟨(R Z1407 u92 92),(R (R Z5839 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2446 44),Z7311,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z564,(R Z4905 u20 20),Z564,Z564⟩,⟨(R u93 Z1484 93),Z6034,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z146,(R (R Z4035 u56 56) u120 120),Z146,Z146⟩,⟨Z908,(R Z5073 u20 20),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6333 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2668 124),(R Z7513 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z305,(R Z4295 u20 20),Z305,Z305⟩,⟨Z1116,(R (R Z5303 u56 56) u120 120),Z1116,Z1116⟩,⟨(R Z1868 u108 108),Z6763,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z3083 124)⟩,⟨⟨Z460,Z4676,Z460,Z460⟩,⟨(R u93 Z1281 93),Z5546,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,(R (R Z7079 u16 16) u80 80),Z2235,Z2235⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4933 u56 56) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1506 29),Z6106,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),(R (R Z7426 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z179,Z4083,Z179,Z179⟩,⟨Z967,(R (R Z5111 u56 56) u120 120),Z967,Z967⟩,⟨(R Z1786 u39 39),Z6402,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R Z7640 u92 92),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4384,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1148,(R Z5368 u20 20),Z1148,Z1148⟩,⟨(R u103 Z2021 103),Z6839,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z498,Z4745,Z498,Z498⟩,⟨Z1328,Z5633,Z1328,Z1328⟩,⟨(R u44 Z2260 44),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4973,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6182,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2574,(R (R Z7450 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),Z4146,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1022,Z5150,Z1022,Z1022⟩,⟨(R u44 Z1820 44),Z6478,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2933 113),Z7816,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z365,Z4470,Z365,Z365⟩,⟨Z1196,Z5433,Z1196,Z1196⟩,⟨(R u103 Z2063 103),Z6931,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3327⟩,⟨⟨Z517,(R Z4784 u20 20),Z517,Z517⟩,⟨Z1368,Z5711,Z1368,Z1368⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7291,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3959 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z830,Z5006,Z830,Z830⟩,⟨(R Z1627 u16 16),Z6270,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2612 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z4226,Z281,Z281⟩,⟨(R u93 Z1070 93),Z5224,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1836 44),Z6586,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z401 u80 80),(R (R Z4538 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1235,(R (R Z5490 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2171,(R Z6971 u92 92),Z2171,Z2171⟩,Z3392⟩,⟨⟨Z545,Z4831,Z545,Z545⟩,⟨(R Z1411 u92 92),Z5958,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2482 u108 108) u110 110),Z7320,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z573,Z4909,Z573,Z573⟩,⟨(R u93 Z1489 93),Z6050,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z163,Z4054,Z163,Z163⟩,⟨Z923,Z5088,Z923,Z923⟩,⟨Z1712,(R (R Z6342 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2682 49),Z7522,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z317,Z4316,Z317,Z317⟩,⟨Z1121,(R Z5330 u20 20),Z1121,Z1121⟩,⟨(R u102 Z1963 102),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z472,(R (R Z4680 u56 56) u120 120),Z472,Z472⟩,⟨(R u93 Z1293 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2239 u108 108),(R Z7084 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4947 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z6122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),(R (R Z7433 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z183,Z4099,Z183,Z183⟩,⟨Z972,Z5122,Z972,Z972⟩,⟨(R Z1791 u39 39),Z6418,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u63 Z2802 63),Z7666,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z343,(R (R Z4405 u56 56) u120 120),Z343,Z343⟩,⟨Z1160,(R Z5377 u20 20),Z1160,Z1160⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6850,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R (R (R Z3290 u56 56) u60 60) u62 62)⟩,⟨⟨Z502,Z4754,Z502,Z502⟩,⟨Z1350,(R (R Z5643 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u45 Z2297 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),Z4981,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z6198,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4174 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,Z5173,Z1031,Z1031⟩,⟨Z1824,(R Z6502 u92 92),Z1824,Z1824⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R Z377 u16 16),Z4496,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1200,Z5444,Z1200,Z1200⟩,⟨(R u109 Z2115 109),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3351⟩,⟨⟨Z524,(R (R (R Z4795 u20 20) u56 56) u120 120),Z524,Z524⟩,⟨Z1375,(R (R Z5734 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5015,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1631 u16 16),(R (R Z6293 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2616 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4234,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1083 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z6622,Z1847,Z1847⟩,(R u63 Z3011 63)⟩,⟨⟨(R Z405 u80 80),Z4564,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1244,Z5516,Z1244,Z1244⟩,⟨(R (R Z2185 u108 108) u110 110),Z7035,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3427⟩,⟨⟨Z550,(R (R Z4845 u56 56) u120 120),Z550,Z550⟩,⟨Z1419,Z5974,Z1419,Z1419⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),Z7361,(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u44 Z580 44),Z4915,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1494 93),Z6066,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4067,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z932,Z5092,Z932,Z932⟩,⟨Z1736,(R Z6358 u92 92),Z1736,Z1736⟩,⟨(R (R Z2731 u101 101) u125 125),Z7538,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨(R Z325 u39 39),Z4330,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1137,(R Z5347 u20 20),Z1137,Z1137⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R Z6789 u16 16) u80 80),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,(R u126 Z3202 126)⟩,⟨⟨Z486,(R (R Z4696 u56 56) u120 120),Z486,Z486⟩,⟨Z1309,Z5593,Z1309,Z1309⟩,⟨(R u44 Z2244 44),Z7136,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4955,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6138,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2551 113),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z187,(R (R Z4106 u56 56) u120 120),Z187,Z187⟩,⟨Z984,Z5132,Z984,Z984⟩,⟨Z1800,Z6442,Z1800,Z1800⟩,⟨(R u103 Z2832 103),Z7733,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z347,Z4422,Z347,Z347⟩,⟨Z1172,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1172,Z1172⟩,⟨Z2048,Z6880,Z2048,Z2048⟩,Z3317⟩,⟨⟨Z506,(R (R Z4764 u56 56) u120 120),Z506,Z506⟩,⟨(R Z1355 u92 92),Z5666,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2321 109),Z7202,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z749 u16 16),(R (R Z4987 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1581 93),Z6230,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z255,Z4194,Z255,Z255⟩,⟨Z1038,(R (R Z5183 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1828,Z6538,Z1828,Z1828⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z383,Z4515,Z383,Z383⟩,⟨Z1209,Z5454,Z1209,Z1209⟩,⟨Z2133,(R (R Z6943 u16 16) u80 80),Z2133,Z2133⟩,Z3357⟩,⟨⟨Z531,Z4806,Z531,Z531⟩,⟨Z1383,(R (R Z5770 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2421 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u92 92),(R (R Z6302 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7488 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z290,(R Z4254 u20 20),Z290,Z290⟩,⟨Z1098,Z5263,Z1098,Z1098⟩,⟨Z1854,Z6666,Z1854,Z1854⟩,(R u124 Z3028 124)⟩,⟨⟨(R u1 Z420 1),Z4651,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1251 u120 120),Z5527,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u44 Z2191 44),(R (R Z7069 u16 16) u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3454⟩,⟨⟨Z556,Z4861,Z556,Z556⟩,⟨(R (R Z1439 u20 20) u60 60),Z5994,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u49 Z2494 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z561,(R (R Z4890 u56 56) u120 120),Z561,Z561⟩,⟨(R u29 Z1474 29),Z6022,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z905 u20 20),Z5067,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6318 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7501 u92 92),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z300,(R Z4270 u20 20),Z300,Z300⟩,⟨Z1111,(R (R Z5294 u56 56) u120 120),Z1111,Z1111⟩,⟨(R Z1865 u108 108),(R (R Z6733 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4658 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1260 29),Z5537,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2229,(R (R Z7074 u16 16) u80 80),Z2229,Z2229⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4930,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z6094,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z4078,Z176,Z176⟩,⟨(R Z959 u20 20),Z5104,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u102 Z1756 102),Z6386,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z7604,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R u103 Z333 103),Z4370,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1145,(R Z5358 u20 20),Z1145,Z1145⟩,⟨(R u103 Z2010 103),Z6828,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨Z495,Z4740,Z495,Z495⟩,⟨Z1322,Z5611,Z1322,Z1322⟩,⟨(R u44 Z2253 44),(R (R Z7188 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z695 u16 16),Z4968,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),Z6166,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z192,Z4130,Z192,Z192⟩,⟨Z1018,Z5142,Z1018,Z1018⟩,⟨Z1815,Z6462,Z1815,Z1815⟩,⟨(R u113 Z2921 113),Z7775,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z4450,Z359,Z359⟩,⟨Z1186,Z5424,Z1186,Z1186⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6903,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,Z3323⟩,⟨⟨Z511,Z4773,Z511,Z511⟩,⟨Z1360,(R (R Z5694 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2336 45),(R Z7227 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z773 u80 80),(R (R Z4998 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1604 u127 127),Z6254,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2603 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z275,Z4211,Z275,Z275⟩,⟨(R u29 Z1044 29),Z5211,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1833 44),Z6566,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z395,Z4531,Z395,Z395⟩,⟨Z1230,Z5466,Z1230,Z1230⟩,⟨Z2156,Z6953,Z2156,Z2156⟩,Z3378⟩,⟨⟨Z542,(R (R Z4822 u56 56) u120 120),Z542,Z542⟩,⟨(R Z1408 u92 92),(R (R Z5843 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2452 44),Z7314,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z565,Z4906,Z565,Z565⟩,⟨(R u93 Z1485 93),Z6038,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z148,(R (R Z4036 u56 56) u120 120),Z148,Z148⟩,⟨Z920,(R Z5081 u20 20),Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2669 124),(R Z7516 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z306,(R (R (R Z4298 u20 20) u56 56) u120 120),Z306,Z306⟩,⟨Z1117,(R Z5313 u20 20),Z1117,Z1117⟩,⟨(R Z1869 u108 108),Z6778,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨Z465,(R (R Z4677 u56 56) u120 120),Z465,Z465⟩,⟨(R u93 Z1286 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2236 u108 108),(R (R Z7080 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4942 u20 20),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1508 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z180,Z4094,Z180,Z180⟩,⟨Z968,Z5117,Z968,Z968⟩,⟨(R Z1787 u39 39),(R Z6406 u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u126 Z2778 126),(R Z7641 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z340,Z4398,Z340,Z340⟩,⟨Z1154,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1154,Z1154⟩,⟨(R u103 Z2022 103),Z6840,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z499,(R (R Z4747 u56 56) u120 120),Z499,Z499⟩,⟨Z1330,(R (R Z5634 u56 56) u120 120),Z1330,Z1330⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z7192 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3856,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4974,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1564 29),Z6186,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R (R Z7451 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z4162,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,Z5151,Z1025,Z1025⟩,⟨Z1821,Z6490,Z1821,Z1821⟩,(R u113 Z2934 113)⟩,⟨⟨Z366,Z4471,Z366,Z366⟩,⟨Z1197,Z5436,Z1197,Z1197⟩,⟨(R u103 Z2065 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3328⟩,⟨⟨Z518,(R Z4785 u20 20),Z518,Z518⟩,⟨Z1369,(R (R Z5713 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u45 Z2386 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3976,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5007,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1628,Z6278,Z1628,Z1628⟩,⟨(R u113 Z2613 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4227,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1076 93),Z5230,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6606,Z1837,Z1837⟩,(R u126 Z2990 126)⟩,⟨⟨Z402,(R (R Z4539 u56 56) u120 120),Z402,Z402⟩,⟨Z1238,(R (R Z5495 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2182,Z6981,Z2182,Z2182⟩,Z3395⟩,⟨⟨Z546,(R (R Z4834 u56 56) u120 120),Z546,Z546⟩,⟨Z1412,Z5962,Z1412,Z1412⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),(R Z7332 u92 92),(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u44 Z574 44),Z4910,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1490 93),Z6054,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4055,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z924,Z5089,Z924,Z924⟩,⟨(R Z1733 u38 38),(R (R Z6346 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2708 113),Z7525,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z321,Z4318,Z321,Z321⟩,⟨Z1122,(R Z5334 u20 20),Z1122,Z1122⟩,⟨(R u102 Z1966 102),(R (R Z6783 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z475,(R (R Z4693 u56 56) u120 120),Z475,Z475⟩,⟨(R u93 Z1299 93),Z5572,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2240 u108 108),Z7085,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4948 u20 20) u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6126 u92 92),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2532 49),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z184,Z4100,Z184,Z184⟩,⟨Z979,(R (R Z5123 u56 56) u120 120),Z979,Z979⟩,⟨(R u103 Z1796 103),Z6426,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u63 Z2805 63),Z7686,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4406 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1161,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1161,Z1161⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6853,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z503,Z4755,Z503,Z503⟩,⟨Z1352,Z5656,Z1352,Z1352⟩,⟨(R u45 Z2301 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z746 u16 16),Z4984,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6202,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2579 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4175 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1034,(R (R Z5174 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1825,(R Z6518 u92 92),Z1825,Z1825⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z379 u16 16),(R (R Z4498 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1201,Z5447,Z1201,Z1201⟩,⟨(R u109 Z2116 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3352⟩,⟨⟨Z525,Z4799,Z525,Z525⟩,⟨Z1376,Z5738,Z1376,Z1376⟩,⟨(R u109 Z2409 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5017 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1632 u16 16),(R (R Z6294 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2617 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z287,(R (R Z4238 u56 56) u120 120),Z287,Z287⟩,⟨Z1091,Z5248,Z1091,Z1091⟩,⟨Z1848,Z6626,Z1848,Z1848⟩,(R u63 Z3012 63)⟩,⟨⟨Z406,Z4568,Z406,Z406⟩,⟨Z1248,(R (R Z5517 u56 56) u120 120),Z1248,Z1248⟩,⟨(R Z2187 u110 110),(R (R Z7053 u16 16) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3430⟩,⟨⟨Z551,Z4849,Z551,Z551⟩,⟨Z1425,Z5978,Z1425,Z1425⟩,⟨(R u49 Z2490 49),Z7369,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u44 Z581 44),Z4916,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1496 93),Z6070,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z172,Z4070,Z172,Z172⟩,⟨Z933,Z5095,Z933,Z933⟩,⟨(R Z1737 u38 38),Z6362,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2734,(R Z7567 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z328,Z4332,Z328,Z328⟩,⟨Z1140,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1140,Z1140⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R Z6791 u16 16) u80 80),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z488,Z4733,Z488,Z488⟩,⟨Z1310,(R (R Z5594 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u44 Z2246 44),Z7151,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4956,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),Z6146,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z188,(R (R Z4107 u56 56) u120 120),Z188,Z188⟩,⟨Z985,Z5133,Z985,Z985⟩,⟨(R u103 Z1808 103),Z6446,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7740,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z353,Z4426,Z353,Z353⟩,⟨Z1180,(R Z5403 u20 20),Z1180,Z1180⟩,⟨(R (R (R Z2051 u38 38) u39 39) u56 56),Z6882,(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z2051 u38 38) u39 39) u56 56)⟩,Z3318⟩,⟨⟨Z507,(R Z4768 u20 20),Z507,Z507⟩,⟨(R Z1356 u92 92),(R (R Z5668 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2324 109),(R Z7204 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z767,Z4991,Z767,Z767⟩,⟨(R u93 Z1582 93),Z6238,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2589 49),(R (R Z7460 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z261,Z4198,Z261,Z261⟩,⟨(R Z1039 u92 92),(R Z5198 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u44 Z1829 44),Z6546,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u124 Z2976 124)⟩,⟨⟨Z385,Z4516,Z385,Z385⟩,⟨Z1215,Z5457,Z1215,Z1215⟩,⟨Z2136,(R (R Z6944 u16 16) u80 80),Z2136,Z2136⟩,Z3359⟩,⟨⟨Z533,(R (R Z4809 u56 56) u120 120),Z533,Z533⟩,⟨Z1400,(R (R Z5775 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7307,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z883,(R (R Z5043 u56 56) u120 120),Z883,Z883⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R (R Z6305 u16 16) u80 80) u92 92),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7490 u92 92),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4256 u20 20),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1101,(R (R Z5264 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1856,Z6706,Z1856,Z1856⟩,(R u124 Z3029 124)⟩,⟨⟨Z429,Z4652,Z429,Z429⟩,⟨(R Z1252 u120 120),(R (R Z5528 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u44 Z2197 44),(R (R Z7070 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3455⟩,⟨⟨Z557,Z4862,Z557,Z557⟩,⟨(R u29 Z1468 29),Z5998,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2496 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z562,(R (R Z4894 u56 56) u120 120),Z562,Z562⟩,⟨(R u29 Z1477 29),Z6026,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z139,Z4032,Z139,Z139⟩,⟨(R Z906 u20 20),Z5068,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6326 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2662 124),Z7511,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z302,(R Z4293 u20 20),Z302,Z302⟩,⟨Z1112,Z5298,Z1112,Z1112⟩,⟨(R Z1866 u108 108),Z6747,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨Z455,(R (R Z4659 u56 56) u120 120),Z455,Z455⟩,⟨(R u29 Z1261 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2230,(R (R Z7076 u16 16) u80 80),Z2230,Z2230⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3797,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4931,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1503 29),Z6098,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z177,Z4079,Z177,Z177⟩,⟨(R Z960 u20 20),Z5108,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1762,Z6390,Z1762,Z1762⟩,⟨(R u126 Z2769 126),Z7611,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z334,Z4378,Z334,Z334⟩,⟨Z1146,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1146,Z1146⟩,⟨(R u103 Z2013 103),(R Z6836 u92 92),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨Z496,Z4741,Z496,Z496⟩,⟨Z1323,(R (R Z5613 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u44 Z2255 44),(R (R Z7189 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3850,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z714,Z4969,Z714,Z714⟩,⟨(R u29 Z1555 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z193,Z4138,Z193,Z193⟩,⟨Z1019,Z5143,Z1019,Z1019⟩,⟨Z1818,Z6470,Z1818,Z1818⟩,⟨(R u113 Z2927 113),Z7795,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z360,(R (R Z4454 u56 56) u120 120),Z360,Z360⟩,⟨Z1193,Z5426,Z1193,Z1193⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6916,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,Z3324⟩,⟨⟨Z512,Z4774,Z512,Z512⟩,⟨Z1362,(R (R Z5698 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2382,Z7251,Z2382,Z2382⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3887,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z774 u80 80),Z5002,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z6258,Z1606,Z1606⟩,⟨(R u113 Z2604 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,Z4214,Z276,Z276⟩,⟨(R u29 Z1050 29),Z5217,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,Z6570,Z1834,Z1834⟩,(R u124 Z2987 124)⟩,⟨⟨Z398,Z4534,Z398,Z398⟩,⟨Z1232,(R (R Z5469 u56 56) u120 120),Z1232,Z1232⟩,⟨Z2161,Z6958,Z2161,Z2161⟩,Z3382⟩,⟨⟨Z543,Z4827,Z543,Z543⟩,⟨(R Z1409 u92 92),(R (R Z5853 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2459 u16 16),Z7316,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z568,Z4907,Z568,Z568⟩,⟨(R u93 Z1486 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z159,Z4050,Z159,Z159⟩,⟨Z921,(R Z5083 u20 20),Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6338 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2674 124),(R Z7518 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z308,(R (R (R Z4300 u20 20) u56 56) u120 120),Z308,Z308⟩,⟨Z1118,(R Z5322 u20 20),Z1118,Z1118⟩,⟨(R Z1870 u108 108),(R (R Z6780 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z466,(R (R Z4678 u56 56) u120 120),Z466,Z466⟩,⟨(R u93 Z1287 93),Z5566,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2237 u108 108),(R (R Z7081 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z618,(R Z4945 u20 20),Z618,Z618⟩,⟨(R u93 Z1527 93),Z6114,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),(R (R Z7431 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z181,Z4095,Z181,Z181⟩,⟨Z969,Z5120,Z969,Z969⟩,⟨(R Z1788 u39 39),Z6410,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R Z7642 u92 92),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4402,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1155,(R Z5375 u20 20),Z1155,Z1155⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6847,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,Z3264⟩,⟨⟨Z500,(R Z4752 u20 20),Z500,Z500⟩,⟨Z1332,Z5638,Z1332,Z1332⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z7193 u16 16) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3857,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z722 u110 110),(R (R Z4975 u56 56) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1565 29),(R Z6190 u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),(R (R Z7452 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4164,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1027,(R (R Z5153 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1822,(R Z6494 u92 92),Z1822,Z1822⟩,(R Z2942 u125 125)⟩,⟨⟨Z369,Z4487,Z369,Z369⟩,⟨Z1198,Z5438,Z1198,Z1198⟩,⟨(R u102 Z2069 102),(R (R Z6933 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3337⟩,⟨⟨Z519,(R Z4789 u20 20),Z519,Z519⟩,⟨Z1370,Z5732,Z1370,Z1370⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7294 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3986 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5008 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1629 u16 16),Z6286,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2614 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4230,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1077 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1838 44),Z6614,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z403 u80 80),(R (R Z4540 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1239,(R (R Z5499 u56 56) u120 120),Z1239,Z1239⟩,⟨(R (R Z2183 u108 108) u110 110),Z7015,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3408⟩,⟨⟨Z547,Z4839,Z547,Z547⟩,⟨Z1414,Z5966,Z1414,Z1414⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),Z7341,(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u44 Z575 44),Z4911,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1491 93),(R Z6058 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4058 u20 20),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z930,Z5090,Z930,Z930⟩,⟨(R Z1734 u38 38),Z6350,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2714 113),Z7530,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4322,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1133,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1133,Z1133⟩,⟨(R u102 Z1969 102),(R (R Z6784 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u126 Z3195 126)⟩,⟨⟨Z476,(R (R Z4694 u56 56) u120 120),Z476,Z476⟩,⟨Z1304,(R (R Z5573 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2241,Z7086,Z2241,Z2241⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4952,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z6130,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,Z4102,Z185,Z185⟩,⟨Z980,Z5127,Z980,Z980⟩,⟨(R u103 Z1797 103),Z6434,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7687,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4407 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1167,(R Z5397 u20 20),Z1167,Z1167⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6855,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z504,Z4756,Z504,Z504⟩,⟨Z1353,Z5658,Z1353,Z1353⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7200 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z747 u16 16),Z4985,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6210,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2586 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z244 u101 101),(R (R Z4176 u56 56) u120 120),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1036 u92 92),Z5178,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u44 Z1826 44),(R Z6526 u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2971 u62 62)⟩,⟨⟨Z380,(R (R Z4500 u56 56) u120 120),Z380,Z380⟩,⟨Z1203,Z5449,Z1203,Z1203⟩,⟨(R u109 Z2121 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3353⟩,⟨⟨Z529,Z4800,Z529,Z529⟩,⟨Z1380,(R (R Z5739 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7299 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5037,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1641,(R (R Z6298 u16 16) u80 80),Z1641,Z1641⟩,⟨Z2626,(R (R Z7486 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4239 u56 56) u120 120),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1095,Z5253,Z1095,Z1095⟩,⟨Z1850,Z6658,Z1850,Z1850⟩,(R u63 Z3018 63)⟩,⟨⟨(R u1 Z408 1),(R (R Z4574 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1249 u120 120),Z5521,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2188 u108 108) u110 110),Z7067,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3451⟩,⟨⟨Z554,Z4852,Z554,Z554⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5986 u92 92),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u49 Z2491 49),Z7376,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u44 Z585 44),(R (R Z4917 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6078,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2521 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z173,Z4071,Z173,Z173⟩,⟨Z934,Z5096,Z934,Z934⟩,⟨(R u102 Z1749 102),Z6366,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2757 u38 38) u56 56),Z7576,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z329,Z4344,Z329,Z329⟩,⟨Z1142,(R Z5353 u20 20),Z1142,Z1142⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z6792 u16 16) u80 80),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z489,(R Z4735 u20 20),Z489,Z489⟩,⟨Z1315,Z5603,Z1315,Z1315⟩,⟨(R u44 Z2247 44),Z7171,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z671,Z4959,Z671,Z671⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6150,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2553 113),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,(R (R Z4108 u56 56) u120 120),Z189,Z189⟩,⟨Z986,(R (R Z5134 u56 56) u120 120),Z986,Z986⟩,⟨(R u103 Z1809 103),(R Z6449 u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2895 49),Z7747,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,Z4430,Z354,Z354⟩,⟨Z1181,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1181,Z1181⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z6886 u16 16) u80 80),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,Z3319⟩,⟨⟨Z508,Z4769,Z508,Z508⟩,⟨(R Z1357 u92 92),Z5688,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z7209,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z768,Z4995,Z768,Z768⟩,⟨(R u93 Z1590 93),Z6242,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z268,Z4202,Z268,Z268⟩,⟨(R Z1040 u92 92),(R Z5203 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1830,Z6554,Z1830,Z1830⟩,(R u126 Z2979 126)⟩,⟨⟨Z386,Z4526,Z386,Z386⟩,⟨(R (R Z1224 u20 20) u56 56),Z5458,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u44 Z2150 44),(R (R Z6945 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3372⟩,⟨⟨Z536,Z4816,Z536,Z536⟩,⟨Z1403,(R (R Z5779 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2435,(R Z7309 u92 92),Z2435,Z2435⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z900,(R (R Z5047 u56 56) u120 120),Z900,Z900⟩,⟨(R Z1656 u80 80),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7491,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4258 u20 20),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1102,Z5271,Z1102,Z1102⟩,⟨Z1857,(R (R Z6716 u16 16) u80 80),Z1857,Z1857⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z434 65),Z4654,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1253 u120 120),Z5532,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u44 Z2198 44),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3456⟩,⟨⟨Z558,Z4863,Z558,Z558⟩,⟨(R u29 Z1469 29),Z6006,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30749 ok30749)
