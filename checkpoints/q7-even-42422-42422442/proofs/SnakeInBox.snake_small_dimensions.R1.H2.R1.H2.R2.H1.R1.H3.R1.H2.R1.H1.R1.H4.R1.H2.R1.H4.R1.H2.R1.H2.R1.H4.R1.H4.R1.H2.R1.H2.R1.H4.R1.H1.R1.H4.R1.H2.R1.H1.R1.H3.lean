import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s33502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 3154468875) (lf 95663283355664) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 131948912230464) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107217) (lf 828759097989333006) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1140924421) (lf 783718705078321192) (lf 1140924421) (lf 1140924421)) (node (lf 132503030833321) (lf 8855247895680004816936) (lf 132503030833321) (lf 132503030833321)) (node (lf 778333) (lf 1130484879725854732) (lf 778333) (lf 778333)) (node (lf 17114783987) (lf 1071971072335528016) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220629) (lf 1080962877555081268) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 1135001672419377196) (lf 135802505322663) (lf 135802505322663)) (node (lf 15638241445) (lf 1130533259983028262) (lf 15638241445) (lf 15638241445)) (lf 17249067249)) (node (node (lf 8412490009117514285188) (lf 112161125564492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 9297978767246163886132) (lf 12819292335) (lf 12819292335)) (node (lf 68726792429613) (lf 140754334613612) (lf 68726792429613) (lf 68726792429613)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 1080963973643681808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730827) (lf 131948912312392) (lf 16040730827) (lf 16040730827)) (node (lf 141303419117745) (lf 6789149499130388987926) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9597722763) (lf 1134999476013858856) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1144006672785080360) (lf 1482805) (lf 1482805)) (node (lf 6510321741) (lf 1130511268139532302) (lf 6510321741) (lf 6510321741)) (node (lf 2023609) (lf 1153049060304551992) (lf 2023609) (lf 2023609))) (node (node (lf 1543675913) (lf 100066497658934) (lf 1543675913) (lf 1543675913)) (node (lf 3825639465) (lf 9298239971626505338924) (lf 3825639465) (lf 3825639465)) (node (lf 7986798663) (lf 135251742343195) (lf 7986798663) (lf 7986798663)) (lf 3178761)) (node (node (lf 100617059360903) (lf 139646433148995) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 98962489655348) (lf 1614019) (lf 1614019)) (node (lf 139104127590605) (lf 6789149491433807593480) (lf 139104127590605) (lf 139104127590605)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 94562496643088) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 1080976068271767568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395921) (lf 131948912312406) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 140749300858916) (lf 2007157) (lf 2007157))) (node (node (lf 13758472331) (lf 1080958479508570156) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573477) (lf 1144006672785342504) (lf 134702322573477) (lf 134702322573477)) (node (lf 942147) (lf 1130531059751780372) (lf 942147) (lf 942147)) (node (lf 2089211) (lf 9076861048134287851600) (lf 2089211) (lf 2089211))) (node (node (lf 1564823) (lf 10939449408) (lf 1564823) (lf 1564823)) (node (lf 94905178124558540946620442) (lf 8855256906177794457646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 62129453998121) (lf 1130512371275055172) (lf 62129453998121) (lf 62129453998121)) (lf 3408153)) (node (node (lf 57728185999397) (lf 1135039055815114819) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 1144014369366474806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324271) (lf 7305793433487435923464) (lf 69826438324271) (lf 69826438324271)) (lf 3391835))) (node (node (node (lf 4764852231) (lf 112163272884240) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221927) (lf 774711499179786280) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728661) (lf 1130485978969063432) (lf 1728661) (lf 1728661)) (node (lf 2007221) (lf 891813893100847160) (lf 2007221) (lf 2007221))) (node (node (lf 1433743) (lf 1135002774548742190) (lf 1433743) (lf 1433743)) (node (lf 30239992635415) (lf 810742497369554988) (lf 30239992635415) (lf 30239992635415)) (node (lf 1597603) (lf 140747554906134) (lf 1597603) (lf 1597603)) (lf 2089087)) (node (node (lf 55528894341157) (lf 139646432993344) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074925) (lf 9298077843139431333934) (lf 4094074925) (lf 4094074925)) (node (lf 15906726059) (lf 1062963868517138459) (lf 15906726059) (lf 15906726059)) (lf 3375405)) (node (node (lf 101716168319113) (lf 1134999473395925008) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532530700077006856) (lf 1144014369366736950) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17114718439) (lf 792723703766220812) (lf 17114718439) (lf 17114718439)) (lf 3211625)))) (node (node (node (node (lf 548875) (lf 3228021) (lf 548875) (lf 548875)) (node (lf 15772000427) (lf 1144009971319816208) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 138546787385408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192074417) (lf 140749300678670) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4899282953) (lf 107213658521640) (lf 4899282953) (lf 4899282953)) (node (lf 131953275011240) (lf 819747495990444072) (lf 131953275011240) (lf 131953275011240)) (node (lf 761883) (lf 1130504670935449612) (lf 761883) (lf 761883)) (node (lf 16577781943) (lf 140753059053672) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925139) (lf 1144013272338382900) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 94564443029548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443547845) (lf 140754334040102) (lf 16443547845) (lf 16443547845)) (lf 3187075)) (node (node (lf 30239724216359) (lf 1080976068271767619) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325167) (lf 98962489475124) (lf 17114325167) (lf 17114325167)) (node (lf 139104396091627) (lf 792710509358055432) (lf 139104396091627) (lf 139104396091627)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 112155286831120) (lf 97318390292621) (lf 97318390292621)) (node (lf 13624729743) (lf 1144046255204073544) (lf 13624729743) (lf 13624729743)) (node (lf 9445818464107209818288) (lf 140749300744214) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 909820592747806859) (lf 1144021519011135528) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64324987412517) (lf 1080956277062434856) (lf 64324987412517) (lf 64324987412517)) (node (lf 8523620447) (lf 1130537656418992142) (lf 8523620447) (lf 8523620447)) (node (lf 2007273) (lf 1153055657374416952) (lf 2007273) (lf 2007273))) (node (node (lf 1261038683465875464) (lf 1135007169977540662) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12416639145) (lf 810743594733699118) (lf 12416639145) (lf 12416639145)) (node (lf 16577798375) (lf 1130511270958104632) (lf 16577798375) (lf 16577798375)) (lf 3522827)) (node (node (lf 8486322024707362447522) (lf 131948912312387) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 1080962874132398132) (lf 1613893) (lf 1613893)) (node (lf 9298240007368016167116) (lf 882802293115224072) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3457353))) (node (node (node (lf 11074117765) (lf 98959536447504) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 131948912230416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843385361) (lf 1144046255204073558) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936101522781798452) (lf 1153051257985663012) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918828891447050372) (lf 1144021519279570988) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 6641611587432091074604) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990885) (lf 140754333892628) (lf 1990885) (lf 1990885)) (node (lf 68727329366109) (lf 9076870070726705397868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 303139) (lf 10939531328) (lf 303139) (lf 303139)) (node (lf 2056381) (lf 918829986595995694) (lf 2056381) (lf 2056381)) (node (lf 13282128667113555558440) (lf 1130534361507938372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195173)) (node (node (lf 10920940896786378440712) (lf 1144046255204073539) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120453701) (lf 1144014369366540342) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735787) (lf 7674737322161552801800) (lf 140203907735787) (lf 140203907735787)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 6442999824) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 774711501327269928) (lf 105015105872015) (lf 105015105872015)) (node (lf 1613973) (lf 138000521560072) (lf 1613973) (lf 1613973)) (node (lf 16443547829) (lf 1071957878195994680) (lf 16443547829) (lf 16443547829))) (node (node (lf 44531361882121) (lf 819754099167117364) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 819749694476828716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852597349) (lf 138000521789476) (lf 7852597349) (lf 7852597349)) (lf 14093884496544902529086)) (node (node (lf 99517413531813) (lf 13086933064) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548469) (lf 1135002771931185198) (lf 1548469) (lf 1548469)) (node (lf 68727060930667) (lf 1130538760359821392) (lf 68727060930667) (lf 68727060930667)) (lf 3522861)) (node (node (lf 128105521225897) (lf 819749693805658128) (lf 128105521225897) (lf 128105521225897)) (node (lf 1679563) (lf 112155286896704) (lf 1679563) (lf 1679563)) (node (lf 9372026984762366017710) (lf 936845488912203788) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3211639) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 98962489376784) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 1144052852273938496) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347177) (lf 828759098391986196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 92368171745412) (lf 918826688060915747) (lf 92368171745412) (lf 92368171745412)) (node (lf 7717953587) (lf 9297978760649094119464) (lf 7717953587) (lf 7717953587)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 17249001717) (lf 140753461706862) (lf 17249001717) (lf 17249001717))) (node (node (lf 1237015) (lf 100066497396790) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9371864818334892130348) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 138001864065092) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 1144026466477916236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 98962489540660) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 139104127639725) (lf 6789041405042750504968) (lf 139104127639725) (lf 139104127639725)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 138546787123216) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362766901390) (lf 1135019264605601868) (lf 114362766901390) (lf 114362766901390)) (node (lf 7986896947) (lf 1153049058022850582) (lf 7986896947) (lf 7986896947))) (node (node (lf 24740152582149) (lf 94568939257900) (lf 24740152582149) (lf 24740152582149)) (node (lf 64325255864341) (lf 8855355982071061905448) (lf 64325255864341) (lf 64325255864341)) (node (lf 193520556818524) (lf 1130493676355878932) (lf 193520556818524) (lf 193520556818524)) (node (lf 17248886969) (lf 1153030369411907652) (lf 17248886969) (lf 17248886969))) (node (node (lf 153935386148872) (lf 10939334720) (lf 153935386148872) (lf 153935386148872)) (node (lf 499763) (lf 8855247898978539700270) (lf 499763) (lf 499763)) (node (lf 16040911047) (lf 1130531062167699512) (lf 16040911047) (lf 16040911047)) (lf 3162383)) (node (node (lf 1384489) (lf 138546787385411) (lf 1384489) (lf 1384489)) (node (lf 11953940561512599404548) (lf 9372026952319524274228) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9298226494919463764140) (lf 1107982274484158472) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539277))) (node (node (node (lf 13221798021) (lf 100060054863888) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 138546787385360) (lf 61026049810447) (lf 61026049810447)) (node (lf 16107839692) (lf 1144052852273938528) (lf 16107839692) (lf 16107839692)) (node (lf 16443662517) (lf 1107982276497424422) (lf 16443662517) (lf 16443662517))) (node (node (lf 9961448974183116652550) (lf 107214061174830) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 783720899605282860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1990887) (lf 1130511268676403222) (lf 1990887) (lf 1990887)) (lf 14020088513050675216444)) (node (node (lf 1351843) (lf 131948912074816) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 1135002771931004974) (lf 1466539) (lf 1466539)) (node (lf 16175145189) (lf 1130517868967493702) (lf 16175145189) (lf 16175145189)) (lf 3326245)) (node (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 9298077847537477845046) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194343) (lf 1153049057083326472) (lf 16175194343) (lf 16175194343)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 138549404860432) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651750) (lf 783718698971414568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426781003799) (lf 1130517864806744072) (lf 65426781003799) (lf 65426781003799)) (node (lf 65428660084791) (lf 891820490170613828) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1225023080250834952) (lf 98960878886964) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 105015777091751) (lf 8855256905078282829868) (lf 105015777091751) (lf 105015777091751)) (node (lf 7315693637) (lf 1130538757407031332) (lf 7315693637) (lf 7315693637)) (lf 141304358953199)) (node (node (lf 125906229469349) (lf 131954482479176) (lf 125906229469349) (lf 125906229469349)) (node (lf 2072765) (lf 1144009971320225838) (lf 2072765) (lf 2072765)) (node (lf 68726792478765) (lf 1130534363923857512) (lf 68726792478765) (lf 68726792478765)) (lf 3457327)) (node (node (lf 8560081976655523119240) (lf 1080958476085461008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663115) (lf 138546787188800) (lf 1663115) (lf 1663115)) (node (lf 62129856913489) (lf 7674674273965792755724) (lf 62129856913489) (lf 62129856913489)) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 100059853537296) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062963875027697860) (lf 1135019264605519944) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057660081) (lf 1153022669609173012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1006739467) (lf 92369916264488) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 92364748619816) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 140754333827084) (lf 1728715) (lf 1728715)) (node (lf 17249001705) (lf 1153029269094957112) (lf 17249001705) (lf 17249001705))) (node (node (lf 5838921751) (lf 107214598111286) (lf 5838921751) (lf 5838921751)) (node (lf 4362543159) (lf 1144008871808516140) (lf 4362543159) (lf 4362543159)) (node (lf 7047274535) (lf 138004548419692) (lf 7047274535) (lf 7047274535)) (lf 3449251)) (node (node (lf 96218610196615) (lf 131948912230467) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 918833286473154612) (lf 565315) (lf 565315)) (node (lf 132507057823917) (lf 792723703497785352) (lf 132507057823917) (lf 132507057823917)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 112161125400643) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 131948912115728) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1144026463994642508) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1153012775078117412) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797105876965343236) (lf 94563771899948) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025198314593337364) (lf 1134999473396301864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 843877) (lf 1130504671472320532) (lf 843877) (lf 843877)) (node (lf 2056315) (lf 9076861041537218084932) (lf 2056315) (lf 2056315))) (node (node (lf 1548437) (lf 112161125400640) (lf 1548437) (lf 1548437)) (node (lf 516123) (lf 819750794525327406) (lf 516123) (lf 516123)) (node (lf 15503777959) (lf 1130537659237564472) (lf 15503777959) (lf 15503777959)) (lf 3457297)) (node (node (lf 31338833174537) (lf 139646433230915) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026932878448541828) (lf 100061330014262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929839) (lf 7674674271766769500168) (lf 62129856929839) (lf 62129856929839)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 13086752784) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 1144052852273938448) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990867) (lf 17181925403) (lf 1990867) (lf 1990867)) (node (lf 2072821) (lf 9076861025044543668262) (lf 2072821) (lf 2072821))) (node (node (lf 11745222795) (lf 95668451147822) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 6715425585324827770924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1925315) (lf 1130533258909286422) (lf 1925315) (lf 1925315)) (lf 9445872513900345131196)) (node (node (lf 1351717) (lf 138546787147840) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 1135002771931070510) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 1130537660177088582) (lf 1925227) (lf 1925227)) (lf 3260711)) (node (node (lf 128104984289447) (lf 92363272028176) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 1135007169977696310) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194287) (lf 1153056753664835592) (lf 16175194287) (lf 16175194287)) (lf 3260771))) (node (node (node (lf 13355901063) (lf 139646432993296) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 810740296735686696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 1130537656016338952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 65427854778423) (lf 936857585956028486) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12013723795) (lf 98962489376803) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 918828887084367916) (lf 100617327796375) (lf 100617327796375)) (node (lf 6778560549) (lf 1130511269750145062) (lf 6778560549) (lf 6778560549)) (lf 1153061709118554302)) (node (node (lf 125905692565637) (lf 139651063988296) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523358271) (lf 819754092523339828) (lf 8523358271) (lf 8523358271)) (node (lf 68727060930637) (lf 1130534364192292972) (lf 68727060930637) (lf 68727060930637)) (lf 3424567)) (node (node (lf 1400875) (lf 819750793317302288) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1080976068271767616) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657386792662138960) (lf 1153049057351761932) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3375473))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (node (lf 7181033515) (lf 95663954444304) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 138546787303488) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192107185) (lf 936845489046421518) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2751602697) (lf 810740302842593320) (lf 2751602697) (lf 2751602697)) (node (lf 97318457409704) (lf 9297969753449839362088) (lf 97318457409704) (lf 97318457409704)) (node (lf 761939) (lf 1130494775330652172) (lf 761939) (lf 761939)) (node (lf 16577880247) (lf 140751448440912) (lf 16577880247) (lf 16577880247))) (node (node (lf 3556941843) (lf 1080962874132160564) (lf 3556941843) (lf 3556941843)) (node (lf 135801968320663) (lf 1144008871808335916) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443613413) (lf 1130534359494672422) (lf 16443613413) (lf 16443613413)) (lf 17249050865)) (node (node (lf 8412526037914533249156) (lf 112156629106755) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564855) (lf 9371765743541136310324) (lf 1564855) (lf 1564855)) (node (lf 68726792233005) (lf 140754334629998) (lf 68726792233005) (lf 68726792233005)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059404) (lf 1135007169977434128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040730823) (lf 138546787385416) (lf 16040730823) (lf 16040730823)) (node (lf 9445818464107210014928) (lf 7305658333195195957270) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476770955) (lf 1135014319756378152) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 918826688061177896) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389402717) (lf 1130517865209397262) (lf 8389402717) (lf 8389402717)) (node (lf 17248985321) (lf 9076861034940148318264) (lf 17248985321) (lf 17248985321))) (node (node (lf 3825393685) (lf 100062001127478) (lf 3825393685) (lf 3825393685)) (node (lf 4362543145) (lf 9372026947921477763116) (lf 4362543145) (lf 4362543145)) (node (lf 7986798631) (lf 138005219508342) (lf 7986798631) (lf 7986798631)) (lf 3211529)) (node (node (lf 127005875364007) (lf 139651063988310) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 1080962874132316212) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 7305658325498614562824) (lf 139104127590573) (lf 139104127590573)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 107213926793232) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1135019264605519888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418129) (lf 138546787385430) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329415221) (lf 8560118002699601379364) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11610988677) (lf 1135001675037114412) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573461) (lf 9298239969427482083368) (lf 134702322573461) (lf 134702322573461)) (node (lf 106994141370981130044981282) (lf 1130533258775068692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056435) (lf 1153051260938453072) (lf 2056435) (lf 2056435))) (node (node (lf 1564815) (lf 5771911232) (lf 1564815) (lf 1564815)) (node (lf 1564861) (lf 9297978763947629002798) (lf 1564861) (lf 1564861)) (node (lf 13282160193960349040712) (lf 1130517868833275972) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424537)) (node (node (lf 57727112224777) (lf 1135039060579942512) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504384708614) (lf 100062001168438) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826438291503) (lf 7674728314962298044424) (lf 69826438291503) (lf 69826438291503)) (lf 3490139))) (node (node (node (lf 2617434119) (lf 5771911184) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221903) (lf 774711499716657192) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443400389) (lf 1130493675550572552) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 936849889374634040) (lf 16980549861) (lf 16980549861))) (node (node (lf 9346855575561) (lf 1135014320159031342) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 8855247897879028072492) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929278100447367282850) (lf 140754333909014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 69826975227999)) (node (node (lf 88255274414894044227608610) (lf 139651063988288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 9371864819434403758126) (lf 8389107765) (lf 8389107765)) (node (lf 16040943787) (lf 1130533262801600592) (lf 16040943787) (lf 16040943787)) (lf 3391789)) (node (node (lf 128105521160357) (lf 1144006672784883728) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 9298239977124063477814) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 792724803277864972) (lf 140203773452463) (lf 140203773452463)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 819754091852234768) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 139646433230912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419363537) (lf 7674674275065304383502) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 79791760605864921497911300) (lf 92363808899107) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 7527091329569755938856) (lf 1466419) (lf 1466419)) (node (lf 778315) (lf 1130511268005314572) (lf 778315) (lf 778315)) (node (lf 140204310421687) (lf 1071986465498316908) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12147925125) (lf 1144013269854871604) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 1135001672419442732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443547813) (lf 101166881374235) (lf 16443547813) (lf 16443547813)) (lf 3195139)) (node (node (lf 30239724199943) (lf 1080976073842098252) (lf 30239724199943) (lf 30239724199943)) (node (lf 2089151) (lf 1080962874132135988) (lf 2089151) (lf 2089151)) (node (lf 132507057873101) (lf 6789032397843495747592) (lf 132507057873101) (lf 132507057873101)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 5771886608) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040681615) (lf 1144052852273938504) (lf 16040681615) (lf 16040681615)) (node (lf 9445818463007429755056) (lf 1153022669743390742) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1155085) (lf 810742495423397932) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 1134999473396187176) (lf 64324987412501) (lf 64324987412501)) (node (lf 8523604055) (lf 1130538755930636302) (lf 8523604055) (lf 8523604055)) (node (lf 16443580601) (lf 1153056756886061112) (lf 16443580601) (lf 16443580601))) (node (node (lf 153933104447496) (lf 1135014320695902262) (lf 153933104447496) (lf 153933104447496)) (node (lf 12416622761) (lf 7527082325669036064814) (lf 12416622761) (lf 12416622761)) (node (lf 15638257863) (lf 1130512370469748792) (lf 15638257863) (lf 15638257863)) (lf 3195149)) (node (node (lf 8486285992611741450374) (lf 131954482479200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940561512800755778) (lf 1135006070466150452) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 9298240007368016167084) (lf 891809492369981448) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 98960543219728) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 138546787303440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192721) (lf 1144052852273938518) (lf 62128917192721) (lf 62128917192721)) (node (lf 1675403390463279156) (lf 828759099599945766) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1171471) (lf 819750800632234030) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 6715398563727063498796) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876163) (lf 1130494776001740822) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 9076897092324469669996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 319523) (lf 6442999872) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 95663283503150) (lf 1564851) (lf 1564851)) (node (lf 13282160193960348811304) (lf 1130537660042870852) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3227941)) (node (node (lf 10920940896786378424328) (lf 1144046259834699888) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259987013) (lf 918834385313693750) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 8560181037701221892104) (lf 16175194347) (lf 16175194347)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 13087014928) (lf 10134560903) (lf 10134560903)) (node (lf 131404458746023) (lf 9297933724652820332584) (lf 131404458746023) (lf 131404458746023)) (node (lf 2007189) (lf 1130504670667014152) (lf 2007189) (lf 2007189)) (node (lf 2023543) (lf 1098979475960266808) (lf 2023543) (lf 2023543))) (node (node (lf 1224988445433233416) (lf 819754092724666420) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 7527091331768779194412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258181) (lf 1130504672546062372) (lf 7047258181) (lf 7047258181)) (lf 14093884496544902398014)) (node (node (lf 95119098552453) (lf 10939531336) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091061) (lf 1144009971320143918) (lf 16980091061) (lf 16980091061)) (node (lf 62129722712141) (lf 140754334384208) (lf 62129722712141) (lf 62129722712141)) (lf 3359023)) (node (node (lf 128104984289417) (lf 94562295316496) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772262603) (lf 5771952192) (lf 15772262603) (lf 15772262603)) (node (lf 1974385) (lf 1062946278478807052) (lf 1974385) (lf 1974385)) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1080962874132037648) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 112155958018120) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856689) (lf 1098975076034707476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 92368171745412) (lf 918826693899681832) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282405043) (lf 9371765736944066543656) (lf 12282405043) (lf 12282405043)) (node (lf 679963) (lf 1130533258238197772) (lf 679963) (lf 679963)) (node (lf 16577896681) (lf 140753864360052) (lf 16577896681) (lf 16577896681))) (node (node (lf 5838659603) (lf 100060054945846) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558581) (lf 94564443144236) (lf 35737953558581) (lf 35737953558581)) (node (lf 7449944167) (lf 138001998282822) (lf 7449944167) (lf 7449944167)) (lf 3326211)) (node (node (lf 88859811120682653817520134) (lf 1144026468625399884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028284) (lf 1080962874132201524) (lf 175926223028284) (lf 175926223028284)) (node (lf 130307900154029) (lf 6124994647185017716744) (lf 130307900154029) (lf 130307900154029)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 139646432968720) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855844003982) (lf 1144026463994560588) (lf 130855844003982) (lf 130855844003982)) (node (lf 16577896691) (lf 9076861016248450646038) (lf 16577896691) (lf 16577896691))) (node (node (lf 42332338626565) (lf 94562496806956) (lf 42332338626565) (lf 42332338626565)) (node (lf 64324987297813) (lf 9298077839840896450600) (lf 64324987297813) (lf 64324987297813)) (node (lf 1585320401457348688) (lf 1130494775867523092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2105529) (lf 8560226106682844512324) (lf 2105529) (lf 2105529))) (node (node (lf 221203) (lf 4832387136) (lf 221203) (lf 221203)) (node (lf 499755) (lf 9297969756748374245422) (lf 499755) (lf 499755)) (node (lf 16040911015) (lf 1062950674377408539) (lf 16040911015) (lf 16040911015)) (lf 3244303)) (node (node (lf 31338833174565) (lf 138551552344160) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369609413) (lf 9372080995515052818484) (lf 15369609413) (lf 15369609413)) (node (lf 9298240007367613317292) (lf 140749300629512) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 107214597963792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 139646433230864) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 9372081028500401651824) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 140749300875302) (lf 16980549875) (lf 16980549875))) (node (node (lf 1215997189164187654) (lf 918829992434565166) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424759956) (lf 8855220876281263800364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1892547) (lf 1130512368188047382) (lf 1892547) (lf 1892547)) (lf 14020088513050138345532)) (node (node (lf 1368227) (lf 131954482479168) (lf 1368227) (lf 1368227)) (node (lf 2056371) (lf 1144009971319963694) (lf 2056371) (lf 2056371)) (node (lf 15638241449) (lf 1130531063107223622) (lf 15638241449) (lf 15638241449)) (lf 3162407)) (node (node (lf 128104447402149) (lf 783718697226534928) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 9371864823832450269238) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058031) (lf 9076861008551869251592) (lf 132507192058031) (lf 132507192058031)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 138546787147792) (lf 11208351879) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 783718699910938664) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162455) (lf 936856486444400708) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5570224147) (lf 107214463893556) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 9297978762848117375020) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693605) (lf 140754334023716) (lf 7315693605) (lf 7315693605)) (lf 1153061709118619886)) (node (node (lf 125905424130181) (lf 138546787188803) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 9298239972726016966702) (lf 1564735) (lf 1564735)) (node (lf 68727060930661) (lf 1130537662458789992) (lf 68727060930661) (lf 68727060930661)) (lf 3391797)) (node (node (lf 8560118005452542083208) (lf 1135001672419213328) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 139646433034304) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 8707691942095406694412) (lf 62129722695761) (lf 62129722695761)) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 918834384642424848) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 6443155528) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419314385) (lf 1153035863748902932) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2885787659) (lf 107213658783784) (lf 2885787659) (lf 2885787659)) (node (lf 16308953267) (lf 92365419708456) (lf 16308953267) (lf 16308953267)) (node (lf 2056403) (lf 1130494775464869902) (lf 2056403) (lf 2056403)) (node (lf 2105591) (lf 1153030368606601272) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 918834384642531382) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 1080958476085887020) (lf 3825655849) (lf 3825655849)) (node (lf 7986864231) (lf 130853695766555) (lf 7986864231) (lf 7986864231)) (lf 3482023)) (node (node (lf 127005338443943) (lf 131954482479190) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 8855355988668131672116) (lf 581699) (lf 581699)) (node (lf 139104396091597) (lf 6789140484234552836104) (lf 139104396091597) (lf 139104396091597)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 131954482479139) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 138546787188752) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 9298239989218691383372) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 828759099465728036) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017446539126980612) (lf 94568939520044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 1144006672785260584) (lf 101716973740197) (lf 101716973740197)) (node (lf 876647) (lf 1130511268542185492) (lf 876647) (lf 876647)) (node (lf 1024123) (lf 8560226107782356140102) (lf 1024123) (lf 1024123))) (node (node (lf 1548429) (lf 112155286855744) (lf 1548429) (lf 1548429)) (node (lf 1007679) (lf 7527091332868290822190) (lf 1007679) (lf 1007679)) (node (lf 9076870068535266164902) (lf 1130538758749208632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490065)) (node (node (lf 57728185999399) (lf 139651063988320) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 100062001102902) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 8560117987306438590472) (lf 69826572574823) (lf 69826572574823)) (lf 3473751))) (node (node (node (lf 2617319431) (lf 13086818320) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510375) (lf 6420241649148895789096) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728659) (lf 1130480481410842632) (lf 1728659) (lf 1728659)) (node (lf 16980549813) (lf 1153051258119880742) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222791) (lf 95663954616366) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 810742495222071340) (lf 1499191) (lf 1499191)) (node (lf 1925283) (lf 1130534358420930582) (lf 1925283) (lf 1925283)) (lf 1153060609606975676)) (node (node (lf 29140078370853) (lf 138551552344128) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 918829987267182638) (lf 4362575925) (lf 4362575925)) (node (lf 7449976939) (lf 1130538759688732742) (lf 7449976939) (lf 7449976939)) (lf 3309863)) (node (node (lf 101716705222821) (lf 918826688060915728) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874249) (lf 1144014369366655030) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718443) (lf 792711609138135052) (lf 17114718443) (lf 17114718443)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 139651063988240) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526761) (lf 7527082322370501181480) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104419007622332438) (lf 1130538755527983112) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13798732086116386390102) (lf 1044943977013116998) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161207443) (lf 98966986031156) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 94563771875372) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906709733) (lf 1130512369261789222) (lf 15906709733) (lf 15906709733)) (lf 1148555360443678910)) (node (node (lf 125906229436549) (lf 112155958018083) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309039) (lf 7527091336166825705524) (lf 4228309039) (lf 4228309039)) (node (lf 68727060930605) (lf 1130537662727225452) (lf 68727060930605) (lf 68727060930605)) (lf 3506487)) (node (node (lf 3154485291) (lf 95661806960656) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1135019264605519936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792527921232) (lf 9076861010750892507148) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3408241))))) (node (node (node (node (node (lf 286727) (lf 3178869) (lf 286727) (lf 286727)) (node (lf 11745468587) (lf 1080959575597105168) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 139646433148992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419363561) (lf 1062946278613024782) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 4899086345) (lf 819747502097350696) (lf 4899086345) (lf 4899086345)) (node (lf 131953275027628) (lf 9371756729744811786280) (lf 131953275027628) (lf 131953275027628)) (node (lf 761931) (lf 138000521592844) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 1062977067220303976) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 1080971125033140276) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 918828887084433452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906676933) (lf 1130537658029604902) (lf 15906676933) (lf 15906676933)) (lf 141304291885296)) (node (node (lf 8412526040113556504708) (lf 112163273048140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 918833285130879028) (lf 17114325175) (lf 17114325175)) (node (lf 110016824881924623630630956) (lf 140754334679156) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856010252) (lf 1144014369366392848) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027382927) (lf 139646433230920) (lf 14027382927) (lf 14027382927)) (node (lf 9445818464107210014896) (lf 1153012774138593302) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11476787339) (lf 1144006672784883747) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864371) (lf 92364748685352) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369933) (lf 1130531059349127182) (lf 8389369933) (lf 8389369933)) (node (lf 2105589) (lf 1153051259327840312) (lf 2105589) (lf 2105589))) (node (node (lf 3825393673) (lf 1080963977066709046) (lf 3825393673) (lf 3825393673)) (node (lf 101717107974313) (lf 9372080991117006307372) (lf 101717107974313) (lf 101717107974313)) (node (lf 6912794663) (lf 17181311003) (lf 6912794663) (lf 6912794663)) (lf 3293449)) (node (node (lf 127005338427527) (lf 131948912312355) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 1135006070466068532) (lf 1663171) (lf 1663171)) (node (lf 130307497500845) (lf 1153012773199069192) (lf 130307497500845) (lf 130307497500845)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 95668450738192) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 1144026463994478608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 139646433230934) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329300533) (lf 1153022670682914852) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13758472325) (lf 1135014320024813612) (lf 13758472325) (lf 13758472325)) (node (lf 103916265447589) (lf 9372026945722454507560) (lf 103916265447589) (lf 103916265447589)) (node (lf 1892581) (lf 1130534358286712852) (lf 1892581) (lf 1892581)) (node (lf 2056427) (lf 9076861061328427384936) (lf 2056427) (lf 2056427))) (node (node (lf 12751913102) (lf 13086933056) (lf 12751913102) (lf 12751913102)) (node (lf 1548467) (lf 9371765740242601426990) (lf 1548467) (lf 1548467)) (node (lf 13282160193960349040680) (lf 1130531062973005892) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490073)) (node (node (lf 57728185999369) (lf 1144046255204073507) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503777927) (lf 1080963973643829302) (lf 15503777927) (lf 15503777927)) (node (lf 13503521126143666995246) (lf 8560172030501967134728) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 6442737680) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 7527046293573482151976) (lf 131403384971431) (lf 131403384971431)) (node (lf 14161584277) (lf 1130494775062216712) (lf 14161584277) (lf 14161584277)) (node (lf 139104664461493) (lf 1044936280431722552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361898509) (lf 1144009973803499566) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 9297969755648862617644) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876069) (lf 1130494776941264932) (lf 1876069) (lf 1876069)) (lf 69826975227967)) (node (node (lf 88255274378863047984037892) (lf 112163272884296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107757) (lf 95663954772014) (lf 8389107757) (lf 8389107757)) (node (lf 9224444023324234301610) (lf 1130534362313244752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457325)) (node (node (lf 128104447385737) (lf 783720896249823248) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181279307) (lf 9372026953419035902006) (lf 7181279307) (lf 7181279307)) (node (lf 16040911023) (lf 1153012773467504652) (lf 16040911023) (lf 16040911023)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 98960341893136) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 1135039055815114816) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419363505) (lf 1153022669206519822) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 92368171745412) (lf 92363809120296) (lf 92368171745412) (lf 92368171745412)) (node (lf 3691421747) (lf 819747497601056808) (lf 3691421747) (lf 3691421747)) (node (lf 1007711) (lf 1130512367516958732) (lf 1007711) (lf 1007711)) (node (lf 140204310323383) (lf 1108015262517346412) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1220741) (lf 1144021519816441908) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651826838) (lf 918828887755554860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369543845) (lf 101166881923128) (lf 15369543845) (lf 15369543845)) (lf 3219847)) (node (node (lf 56628540203047) (lf 1135019267223158860) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 1135006070465888308) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132507057873069) (lf 1152998479547695112) (lf 132507057873069) (lf 132507057873069)) (lf 3473729))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 6442975248) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 112156629188684) (lf 16040648847) (lf 16040648847)) (node (lf 7986913395) (lf 1153030366324899862) (lf 7986913395) (lf 7986913395))) (node (node (lf 24740152582155) (lf 819749701120606252) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638464533) (lf 1144006672785145896) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585320401457348688) (lf 140754333843470) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2007225) (lf 7674737355146901635140) (lf 2007225) (lf 2007225))) (node (node (lf 153935386165268) (lf 1144014371850010678) (lf 153935386165268) (lf 153935386165268)) (node (lf 101717040857256) (lf 810743596210094126) (lf 101717040857256) (lf 101717040857256)) (node (lf 15638257831) (lf 1130517868027969592) (lf 15638257831) (lf 15638257831)) (lf 3244301)) (node (node (lf 8486322021408760414342) (lf 138546787385379) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 1144013269855109172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8855504637150434525356) (lf 936845488643768328) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 107214463729680) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 139646433148944) (lf 1433647) (lf 1433647)) (node (lf 12396716465226405969936) (lf 1135039055815114848) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980549875) (lf 1044931881714122790) (lf 16980549875) (lf 16980549875))) (node (node (lf 25839664226315) (lf 95668450885678) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322458773) (lf 783720897457799212) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876131) (lf 138000521674774) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347548) (lf 1153056760375722092) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 352291) (lf 13087014976) (lf 352291) (lf 352291)) (node (lf 1564843) (lf 95663954591790) (lf 1564843) (lf 1564843)) (node (lf 13282160193960214593576) (lf 1130538759554515012) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3260709)) (node (node (lf 97318121824421) (lf 1144052854756982908) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 918834385984782390) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090799) (lf 1153030365385375752) (lf 132507192090799) (lf 132507192090799)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 131952334995472) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 9371720700947792756776) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443285653) (lf 1130511267736879112) (lf 16443285653) (lf 16443285653)) (node (lf 69826975260759) (lf 1107986675215024184) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1225023080250851340) (lf 98960341893155) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107957927) (lf 819749695953223724) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258149) (lf 1130531060825522212) (lf 7047258149) (lf 7047258149)) (lf 14093884496544365527102)) (node (node (lf 125905692598437) (lf 6443040835) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548461) (lf 1080959575597514798) (lf 1548461) (lf 1548461)) (node (lf 62129722712109) (lf 1062977062656868379) (lf 62129722712109) (lf 62129722712109)) (lf 3408175)) (node (node (lf 6789194545579406164104) (lf 94563771711504) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980235) (lf 6443040832) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946281) (lf 1071953477733564428) (lf 62129856946281) (lf 62129856946281)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3277175) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1135006070465789968) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 112156629106760) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347153) (lf 140749300727828) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11275411590) (lf 918841537642201128) (lf 11275411590) (lf 11275411590)) (node (lf 12148170899) (lf 92363809095720) (lf 12148170899) (lf 12148170899)) (node (lf 614427) (lf 1130538755796418572) (lf 614427) (lf 614427)) (node (lf 2023669) (lf 140753998577782) (lf 2023669) (lf 2023669))) (node (node (lf 3691175943) (lf 107214598045750) (lf 3691175943) (lf 3691175943)) (node (lf 3825655861) (lf 1080958476085805100) (lf 3825655861) (lf 3825655861)) (node (lf 7986815079) (lf 138002669371472) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 88859811120685952352403462) (lf 10939531350) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223028280) (lf 1135006070465953844) (lf 175926223028280) (lf 175926223028280)) (node (lf 139104396091621) (lf 7305586267904576503816) (lf 139104396091621) (lf 139104396091621)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 112155286896656) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855843971214) (lf 1080976068271931468) (lf 130855843971214) (lf 130855843971214)) (node (lf 16443662547) (lf 1153052356557783062) (lf 16443662547) (lf 16443662547))) (node (node (lf 42334217707533) (lf 107213926957100) (lf 42334217707533) (lf 42334217707533)) (node (lf 93089501971846011145191444) (lf 9371864816135868874792) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 193520556818512) (lf 138000521658388) (lf 193520556818512) (lf 193520556818512)) (node (lf 1908921) (lf 1153035866970128452) (lf 1908921) (lf 1908921))) (node (node (lf 221195) (lf 13086818368) (lf 221195) (lf 221195)) (node (lf 516147) (lf 9371756733043346669614) (lf 516147) (lf 516147)) (node (lf 16577781959) (lf 1130533261190987832) (lf 16577781959) (lf 16577781959)) (lf 3326223)) (node (node (lf 22542605918217) (lf 139646433230883) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931077) (lf 100060390490166) (lf 13758931077) (lf 13758931077)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999)) (lf 3162451))) (node (node (node (lf 1105927) (lf 10939269136) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 1135039055815114768) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7718232147) (lf 137997836312584) (lf 7718232147) (lf 7718232147)) (node (lf 139104664576181) (lf 1153022670817132582) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222795) (lf 918841538044854318) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 9297942734051098345516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1892515) (lf 1130517865746268182) (lf 1892515) (lf 1892515)) (lf 141304224719085)) (node (node (lf 1400995) (lf 138546787123235) (lf 1400995) (lf 1400995)) (node (lf 2056363) (lf 95663283568686) (lf 2056363) (lf 2056363)) (node (lf 16175145129) (lf 1130533262130511942) (lf 16175145129) (lf 16175145129)) (lf 3211559)) (node (node (lf 101716705222823) (lf 810740295393411088) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874309) (lf 100062001283126) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114734831) (lf 1153051256106614792) (lf 17114734831) (lf 17114734831)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 138551552344080) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 783718700582027304) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104422856248672326) (lf 1130533257969762312) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975162423) (lf 1044942877501489220) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10134659219) (lf 918833285130780707) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 9371765739143089799212) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564549) (lf 138000521805862) (lf 7852564549) (lf 7852564549)) (lf 9445881521099734106302)) (node (node (lf 99517413499013) (lf 138551552344136) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 9372026949020989390894) (lf 4362592311) (lf 4362592311)) (node (lf 62129722662989) (lf 1130538761970434152) (lf 62129722662989) (lf 62129722662989)) (lf 3359031)) (node (node (lf 8560118009301034123400) (lf 1144008871808172048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535388921925) (lf 112155958018112) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662171752) (lf 1153022669072302092) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 11068316684945203691532) (lf 100061329932304) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062963875027697804) (lf 131948912230472) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303419314353) (lf 9076861015148939018260) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2885804043) (lf 1080956280485314600) (lf 2885804043) (lf 2885804043)) (node (lf 16308920467) (lf 1080956277062369320) (lf 16308920467) (lf 16308920467)) (node (lf 2056395) (lf 138000521609230) (lf 2056395) (lf 2056395)) (node (lf 17249001657) (lf 8707800052675719594040) (lf 17249001657) (lf 17249001657))) (node (node (lf 12282159239) (lf 107214598225974) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 1135001672419639340) (lf 35737953542185) (lf 35737953542185)) (node (lf 7449927751) (lf 138004682637422) (lf 7449927751) (lf 7449927751)) (lf 3514795)) (node (node (lf 100616656707719) (lf 138546787303491) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 9298077846437966217268) (lf 614467) (lf 614467)) (node (lf 139104396091565) (lf 1153011673687425032) (lf 139104396091565) (lf 139104396091565)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 92369915805712) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 112155958018064) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388905489) (lf 9372026965513663807564) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 1044931881579905060) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797121270128132100) (lf 94564442988588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 1080956277062631464) (lf 101716973740181) (lf 101716973740181)) (node (lf 942183) (lf 1130512368053829652) (lf 942183) (lf 942183)) (node (lf 1040507) (lf 1153049061244076102) (lf 1040507) (lf 1040507))) (node (node (lf 12617678988) (lf 112163272884288) (lf 12617678988) (lf 12617678988)) (node (lf 417835) (lf 819750795464851502) (lf 417835) (lf 417835)) (node (lf 1908841) (lf 140749836845083) (lf 1908841) (lf 1908841)) (lf 3522833)) (node (node (lf 57727112241161) (lf 1135039055815114787) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504451858498) (lf 1080963973643763766) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129856897071) (lf 8707691939896383438856) (lf 62129856897071) (lf 62129856897071)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 112161125400592) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155303) (lf 6641602578033813061672) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728709) (lf 1130481580922486792) (lf 1728709) (lf 1728709)) (node (lf 2007269) (lf 1153052357631524902) (lf 2007269) (lf 2007269))) (node (node (lf 1171591) (lf 107214061436974) (lf 1171591) (lf 1171591)) (node (lf 31339772698647) (lf 7527082324569524437036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990851) (lf 1130537656955863062) (lf 1990851) (lf 1990851)) (lf 1153060609606910140)) (node (node (lf 55528357437477) (lf 139646432968739) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362575917) (lf 918829987938271278) (lf 4362575917) (lf 4362575917)) (node (lf 16040960235) (lf 140754334302278) (lf 16040960235) (lf 16040960235)) (lf 3326247)) (node (node (lf 97318121808009) (lf 92365419511824) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101424440460528091144) (lf 1080963973644025910) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 140203773485231) (lf 6789041407241773760524) (lf 140203773485231) (lf 140203773485231)) (lf 3342691))) (node (node (node (lf 1122313) (lf 774711497837576227) (lf 1122313) (lf 1122313)) (node (lf 132503030849709) (lf 810740297675210792) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248573974) (lf 140754333794312) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13798732086116386390070) (lf 1044949474571255888) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14161436819) (lf 98962489499700) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 94564442964012) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443580645) (lf 1130517866820010022) (lf 16443580645) (lf 16443580645)) (lf 17249067261)) (node (node (lf 6641602578041397330052) (lf 112155958018115) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341879) (lf 819754094670823476) (lf 8523341879) (lf 8523341879)) (node (lf 62129722466349) (lf 1130538762238869612) (lf 62129722466349) (lf 62129722466349)) (lf 3359035)) (node (node (lf 3020251147) (lf 95662343831568) (lf 3020251147) (lf 3020251147)) (node (lf 59929625501773) (lf 1144026463994478656) (lf 59929625501773) (lf 59929625501773)) (node (lf 132507192107241) (lf 792723703900438542) (lf 132507192107241) (lf 132507192107241)) (lf 3441009))))) (node (node (node (node (node (lf 548871) (lf 3195253) (lf 548871) (lf 548871)) (node (lf 11611234443) (lf 1135002771930857488) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 131948912312384) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192074449) (lf 1071953477867782158) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 40134926016521) (lf 92369916002344) (lf 40134926016521) (lf 40134926016521)) (node (lf 131953275027624) (lf 819747495453573160) (lf 131953275027624) (lf 131953275027624)) (node (lf 1007709) (lf 828739301008433164) (lf 1007709) (lf 1007709)) (node (lf 17114783927) (lf 1071984266475061352) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220755) (lf 1135006070465912884) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 94563771940908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906676901) (lf 1130538757541249062) (lf 15906676901) (lf 15906676901)) (lf 3162371)) (node (node (lf 1368103) (lf 1080976071694614604) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 98961818386484) (lf 1564847) (lf 1564847)) (node (lf 110016382146554406048989228) (lf 140754334695542) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375425))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 4832362512) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730767) (lf 1135039055815114824) (lf 16040730767) (lf 16040730767)) (node (lf 8892402629997261095088) (lf 828759098526203926) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624500363) (lf 1144006675268616232) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 92365419773992) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510338135) (lf 1130533258372415502) (lf 6510338135) (lf 6510338135)) (node (lf 17248985273) (lf 1153052358839484472) (lf 17248985273) (lf 17248985273))) (node (node (lf 3825377289) (lf 1135007172595253302) (lf 3825377289) (lf 3825377289)) (node (lf 12416639157) (lf 6715425586424339398702) (lf 12416639157) (lf 12416639157)) (node (lf 16040927463) (lf 17181925552) (lf 16040927463) (lf 16040927463)) (lf 3326217)) (node (node (lf 6715398561535624495238) (lf 131952334995552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 1144013269855027252) (lf 1728707) (lf 1728707)) (node (lf 139104127393965) (lf 828759097586679816) (lf 139104127393965) (lf 139104127393965)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 107214061027344) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 6443155472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750363153) (lf 1135039055815114838) (lf 53331750363153) (lf 53331750363153)) (node (lf 1675407238955417700) (lf 9076861023945032040484) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13758734477) (lf 1144008874291871788) (lf 13758734477) (lf 13758734477)) (node (lf 101716973625493) (lf 9372080988917983051816) (lf 101716973625493) (lf 101716973625493)) (node (lf 1925349) (lf 1130537656821645332) (lf 1925349) (lf 1925349)) (node (lf 2072701) (lf 1153051262549065832) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 6442975267) (lf 1335331) (lf 1335331)) (node (lf 1548459) (lf 95662343979054) (lf 1548459) (lf 1548459)) (node (lf 108807456308923179341512744) (lf 1130533261996294212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178789)) (node (node (lf 10920724715757726105608) (lf 1144046257687216240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 126457193447558) (lf 1135007169977581622) (lf 126457193447558) (lf 126457193447558)) (node (lf 13503584176538450182190) (lf 1153029265873731592) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 10939531280) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 774711500656181288) (lf 131403384971407) (lf 131403384971407)) (node (lf 2007237) (lf 96766150270984) (lf 2007237) (lf 2007237)) (node (lf 16980549813) (lf 1062950678941237304) (lf 16980549813) (lf 16980549813))) (node (node (lf 44531361898505) (lf 1144021519413788718) (lf 44531361898505) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 9371756731943835041836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315726437) (lf 96768029392923) (lf 7315726437) (lf 7315726437)) (lf 14093884496544902529118)) (node (node (lf 88255274414891845003001860) (lf 5771952195) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 1080959575597432878) (lf 12685058221) (lf 12685058221)) (node (lf 1941613) (lf 1130537660848177232) (lf 1941613) (lf 1941613)) (lf 3506477)) (node (node (lf 101716705222793) (lf 810742494416699408) (lf 101716705222793) (lf 101716705222793)) (node (lf 5167996939) (lf 9372080996614564446262) (lf 5167996939) (lf 5167996939)) (node (lf 17114718383) (lf 828759097855115276) (lf 17114718383) (lf 17114718383)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 1138821) (lf 1138821)) (node (lf 15771984011) (lf 918833285130780688) (lf 15771984011) (lf 15771984011)) (node (lf 112713566560397) (lf 1144046255204073536) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 9076861011850404134926) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9195012228) (lf 107213658587176) (lf 9195012228) (lf 9195012228)) (node (lf 3557187603) (lf 8855256902879259574312) (lf 3557187603) (lf 3557187603)) (node (lf 778267) (lf 1130517865075179532) (lf 778267) (lf 778267)) (node (lf 1144050111280365750) (lf 140753327489132) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1482901) (lf 100059853537315) (lf 1482901) (lf 1482901)) (node (lf 9076653868811560468630) (lf 918828888426643500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003074085041038983332) (lf 138001058758712) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293443)) (node (node (lf 88859811120685952419553314) (lf 1135019269370642508) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 1144013269854847028) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 139104127639757) (lf 792711608869699592) (lf 139104127639757) (lf 139104127639757)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 131948912050192) (lf 130303739125925) (lf 130303739125925)) (node (lf 130855844004038) (lf 1080976068271849548) (lf 130855844004038) (lf 130855844004038)) (node (lf 7852679219) (lf 1153035863883120662) (lf 7852679219) (lf 7852679219))) (node (node (lf 42332338626571) (lf 94562295316515) (lf 42332338626571) (lf 42332338626571)) (node (lf 64325255864357) (lf 918826689403387944) (lf 64325255864357) (lf 64325255864357)) (node (lf 1585320401457348688) (lf 1130485979774369812) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2105577) (lf 8560181070686570725444) (lf 2105577) (lf 2105577))) (node (node (lf 153935386165256) (lf 1144014369366499382) (lf 153935386165256) (lf 153935386165256)) (node (lf 516157) (lf 810743596881182766) (lf 516157) (lf 516157)) (node (lf 16577847527) (lf 1044936275599491099) (lf 16577847527) (lf 16577847527)) (lf 3293453)) (node (node (lf 8486322024707295297670) (lf 138549404860512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 9298239976024551850036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298240007368015970476) (lf 1044931879700856840) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 100066497314832) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 131948912312336) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948557) (lf 1144046255204073568) (lf 16174948557) (lf 16174948557)) (node (lf 2007283) (lf 1098975077242667046) (lf 2007283) (lf 2007283))) (node (node (lf 25839664226311) (lf 95662008434734) (lf 25839664226311) (lf 25839664226311)) (node (lf 6936804533563976614036) (lf 783720898934194220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1925351) (lf 1130504671606538262) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347516) (lf 1153056760509939822) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 417827) (lf 131952334995520) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 1080959575597252654) (lf 2056383) (lf 2056383)) (node (lf 15638257833) (lf 140754334285892) (lf 15638257833) (lf 15638257833)) (lf 3309861)) (node (node (lf 101716168335525) (lf 1144052852273938499) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 8855355989767643299894) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203907735783) (lf 8560226073697495678984) (lf 140203907735783) (lf 140203907735783)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 131954482479120) (lf 13355786375) (lf 13355786375)) (node (lf 7010555477762724118670) (lf 6715398561528040243240) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134154513055892) (lf 1130512367248523272) (lf 134154513055892) (lf 134154513055892)) (node (lf 69826975260727) (lf 140749837828152) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1225023080250851336) (lf 98966985769012) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101717107957911) (lf 819749696624312364) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852630117) (lf 1130537657895387172) (lf 7852630117) (lf 7852630117)) (lf 115457101795695841518534718)) (node (node (lf 99517145063557) (lf 13087014984) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091053) (lf 1135002771931267118) (lf 16980091053) (lf 16980091053)) (node (lf 68726792478797) (lf 1130533264412213352) (lf 68726792478797) (lf 68726792478797)) (lf 3440943)) (node (node (lf 8560118009301034123428) (lf 94564442800144) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925323) (lf 131948912115776) (lf 1925323) (lf 1925323)) (node (lf 62129856946257) (lf 140749300662284) (lf 62129856946257) (lf 62129856946257)) (lf 3260781)))) (node (node (node (node (lf 1138823) (lf 3342711) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 1144013269854748688) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 1080976068271767624) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419347121) (lf 8707691946493453205524) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11275411588) (lf 92365419511843) (lf 11275411588) (lf 11275411588)) (node (lf 16308936883) (lf 918826688061112360) (lf 16308936883) (lf 16308936883)) (node (lf 104576584825608356753915930) (lf 140746883817484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896633) (lf 7305793459875714990136) (lf 16577896633) (lf 16577896633))) (node (node (lf 5838659591) (lf 100060390514742) (lf 5838659591) (lf 5838659591)) (node (lf 35737953558569) (lf 1135001672419557420) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047274567) (lf 138004279984232) (lf 7047274567) (lf 7047274567)) (lf 3416479)) (node (node (lf 100617059377319) (lf 6443155523) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223011896) (lf 918833285802065972) (lf 175926223011896) (lf 175926223011896)) (node (lf 132507057823949) (lf 9076473698983914684424) (lf 132507057823949) (lf 132507057823949)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 6443040784) (lf 103915728511117) (lf 103915728511117)) (node (lf 130855441318030) (lf 1135019264605683788) (lf 130855441318030) (lf 130855441318030)) (node (lf 16443662515) (lf 792724804888477732) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652990688889487364) (lf 94568939323436) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 92365419888680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 193520556802128) (lf 828743699054944276) (lf 193520556802128) (lf 193520556802128)) (node (lf 1153056760913526968) (lf 1153049061109858372) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1220749) (lf 112155286831139) (lf 1220749) (lf 1220749)) (node (lf 516139) (lf 819750793988456494) (lf 516139) (lf 516139)) (node (lf 16577781927) (lf 1130534360702631992) (lf 16577781927) (lf 16577781927)) (lf 3440913)) (node (node (lf 57727112241189) (lf 139648916504672) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369543813) (lf 918834384642506806) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574827) (lf 7305739390291907379208) (lf 69826572574827) (lf 69826572574827)) (lf 3359063))) (node (node (node (lf 1006706695) (lf 4496818192) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852390) (lf 1144046255204073488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512451469747699730) (lf 138004279394331) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549861) (lf 1153035864956862502) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171595) (lf 95663283527726) (lf 1171595) (lf 1171595)) (node (lf 9002857884217955877012) (lf 9371729710346070769708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891)) (lf 1153060609606975724)) (node (node (lf 1466531) (lf 138549404860480) (lf 1466531) (lf 1466531)) (node (lf 1126004373065187498) (lf 95663954657326) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1080992019110461608) (lf 1130534361642156102) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227943)) (node (node (lf 97318121824393) (lf 819747494782369808) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 1080963973643943990) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 1153052355618258952) (lf 140203907735727) (lf 140203907735727)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 139648916504592) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 6715425583125804515368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12617996332616565440534) (lf 1130534357481406472) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975031351) (lf 140750643134532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 918833285130903604) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 94562832351276) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852564517) (lf 1130504672680280102) (lf 7852564517) (lf 7852564517)) (lf 1153061709118619838)) (node (node (lf 125906229502117) (lf 139648916504648) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 9372080992216517935150) (lf 4362592303) (lf 4362592303)) (node (lf 62129722662957) (lf 140754334580840) (lf 62129722662957) (lf 62129722662957)) (lf 3408183)) (node (node (lf 8560118009301034107016) (lf 810743593928343568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 51132727140421) (lf 112156629106752) (lf 51132727140421) (lf 51132727140421)) (node (lf 1657386792662171728) (lf 1153035863212032012) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3342703)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059428) (lf 100062001020944) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062962225558880396) (lf 139646433149000) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789224625) (lf 1153011674626949142) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 80396297311661228071944203) (lf 1134999473395925027) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8929043885775664726162) (lf 1134999473396121640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16778936522) (lf 1130504671069667342) (lf 16778936522) (lf 16778936522)) (node (lf 2023657) (lf 1153035866164822072) (lf 2023657) (lf 2023657))) (node (node (lf 100065692762246) (lf 100062001020963) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362543157) (lf 1144008871808598060) (lf 4362543157) (lf 4362543157)) (node (lf 7449927719) (lf 138005085290612) (lf 7449927719) (lf 7449927719)) (lf 3547567)) (node (node (lf 127005875314855) (lf 139648916504662) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 9371864822732938641460) (lf 680003) (lf 680003)) (node (lf 132507057627309) (lf 792724803009429512) (lf 132507057627309) (lf 132507057627309)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 94568939094032) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 112156629106704) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 9372081008709192351820) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 1071953479344177188) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988683) (lf 107213927219244) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 1134999473396383784) (lf 99517816152213) (lf 99517816152213)) (node (lf 876611) (lf 1130517865612050452) (lf 876611) (lf 876611)) (node (lf 2072827) (lf 9076861042636729712710) (lf 2072827) (lf 2072827))) (node (node (lf 1237135) (lf 5771886627) (lf 1237135) (lf 1237135)) (node (lf 352283) (lf 819750796135940142) (lf 352283) (lf 352283)) (node (lf 62129454243881) (lf 140754334187576) (lf 62129454243881) (lf 62129454243881)) (lf 3375385)) (node (node (lf 31338833158153) (lf 1135039058432458864) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736542807803314182) (lf 1135007169977516086) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826572574767) (lf 1153022668803866632) (lf 69826572574767) (lf 69826572574767)) (lf 3539287))) (node (node (node (lf 2617368583) (lf 112155286855696) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 6715389554328785485864) (lf 97318524477583) (lf 97318524477583)) (node (lf 2007251) (lf 1130484879457419272) (lf 2007251) (lf 2007251)) (node (lf 16443547829) (lf 882806693846089784) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222791) (lf 1080959579020197934) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 810742496698466348) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990819) (lf 1130538756467507222) (lf 1990819) (lf 1990819)) (lf 1139548161054703804)) (node (node (lf 29140078338053) (lf 139648916504640) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389140541) (lf 8855355985369596788782) (lf 8389140541) (lf 8389140541)) (node (lf 15906726091) (lf 1130531063778312272) (lf 15906726091) (lf 15906726091)) (lf 3457321)) (node (node (lf 128104984289445) (lf 1080956277062172688) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532530700077023240) (lf 1135007169977778230) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040943791) (lf 1153003977374351372) (lf 16040943791) (lf 16040943791)) (lf 3178857))) (node (node (node (lf 1140924423) (lf 774711505823563816) (lf 1140924423) (lf 1140924423)) (node (lf 132503030849705) (lf 810740298346299432) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038389123694614) (lf 1130481581190922252) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798700558169410289718) (lf 1062963873080770640) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 945853788350218387) (lf 107214464090164) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015642742935) (lf 1080958476085624876) (lf 105015642742935) (lf 105015642742935)) (node (lf 15638241477) (lf 1130531060959739942) (lf 15638241477) (lf 15638241477)) (lf 141304359002353)) (node (node (lf 8412526040113757855906) (lf 112156629106723) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 8855256909476329340980) (lf 8523341871) (lf 8523341871)) (node (lf 68726792429645) (lf 140753326931995) (lf 68726792429645) (lf 68726792429645)) (lf 3391803)) (node (node (lf 7181017131) (lf 918829986595848208) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162573) (lf 6443155520) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419363565) (lf 792724803412082702) (lf 141303419363565) (lf 141303419363565)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p33502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3a80bc0d900513c3e1798f0ea02b13a47d44fe98a2e3f327cfc5371fd13cc61cc80331e611c9e3938f9f0a8d3d462f38f50a0271d7426187850fb93f7e03c8fde88c3118424f5011874601e41e348178372016c40b4f5589523d523f5c81d0fd5403e1f4849ea01b13d4325473190361cc2407c75d0c961e14407500b808a023a3bec82d0efa0d023d1c7a30a3940260d88094a00f0b747ee500582a63c3a801c041011d3ede7db80d0902f148c7c8862d0cfe205c3ae4fed808202323d1c0d10e661e8a3cbc797103a019c7f65001807e02327ffc03f011d3ff616e8192882f0e8402584169ff709342e24ff987d210ca7c8c14b1f213fde2ad85869da7156c7694ff588b6127a7f9c25f1e893fc61cd82e51f863f747e9cfd30f49105e20b83b8881f103c24f4fef87320eba28ec51d077d3f1e7e3875c86031a0427142fb85f60c041ab48178f0a205a3ebc81d0fae130a3cdc15303591c46388879a9fdb1e847c64feb8296016c7c8c5231f213fa617a81ac9fcf0b6c08f4fe5873200cc1d74fe3841a0d5a7c0cf810f2d3f860198fc89fbf14ac7a54fdd829614940c94fdb805e3df27ecc2611e893f5e0f380949f8b3f143ae4237846e08a41ab4fd582320f027e9c7c50eb5135e26b85e89fa3139c2a44fcf9f9615227e6c3bf1f973dc43ef4fc9873213d41d74fc78f0a1e9c1df42d985ca0b627e2c7850fce15127e1c52108e60f02392c7c50e493f060358092861b14d403783c686170c2c1a5830c9ec305247b042d982960b627dfc0431f7b01bc0494fbb823e00440474fb982960b7c0dd81931efe152a7dbc7570e67204c39942d98a32018c0c942d585b20d1416a4f0f80f63c3a33dc4c30cf61f5c40e88109f6b17543794f1b87123c6a7d9cfb1171a0d9456d4fb186be0d6c1ae8ae49f5f00fc046801701913d263438f489f5b0544024817c8b670fa421845af8b66131c2d74fab8d76129405a8f5b0b06088c412876590021d923b4c7930ed13ea628b85489f4f14340c242f786060bdc0f74fa588ca127a7d1c38106093e8626284c70bd13b7612c86bd1db93e7e3c287e69f3b141477f4165829200d410d81649f37043c1694f9981420322740ce7f1d0217b473e4f9782a606be29b81ae9f2b110c2bc8ec28f0720dc1a087930f05206617588310ef320643bc463f88b218fa403c81d100d3e4e0aa820700513df602e8f7c9f230b7c0c94f8f8036138a7c6c525077f0e6c1df4f8b8736019c1e04f898e9a202e3fa880a9f0f0a4c1ab4f8582a614cc2714f838faa1c827c0c81d0e453dfe3ea87de9efb0e6c1df808b0f3e206c3904f7b87b60f3c6374f799a720ab46634edb8d763b6a7bbc4e30d8618e424f4f7586821e1c416877c90430ddc1c7471790421c5c3e484b09ee70d7c36743ad87320eb27b8c81b0f3d3dbe16f8a889edb05240b246cf8d761b3a7b5c06b011d3da60f781f70332023a366c6bb0d993d9e35d83630d9d18d636186349ecb0e6427583d507593d8e231849e8c6b18d424f4f61855a13b401c81669ebf199c36d4f5d87161be2242c48509613bae19d832f1dd53cfe1bb8f3e8ca7194c2714f5b86ca160c3694f5986be128c2538f57896612161c9840b8f9e1f443c74407880e1214205470d8d7e196436f46dd894a15e476d46338d7e1b6c36e86330a06138a04bc1510086142c16481e10305025604b800d01291c2e005870d0e153d5625986ed1ea73b543e3474390321d0a7a8c3890df53d3e28081d30aad3d3627681649e970e8c1e34f49870a1bd27a3c621050d3d160a9852d03b206aa799c1cd04620a0a003c00700023cca7a1c29b06ad3d0614983069e7f0d7c1c94f3d90361f7a79dc0f5023d1bee36086fa9e730e840a8805100513cde79a8548901b1f7c3f8c81b0fe11c46388880c9e6b1d243f047518a1a01441dc4749903a1d2238ac7150ea1097612e825b06ad3cce27585491e633c141d74f2f893e0d2409e4f2b884a3caa796c5070b593cae21182749e531b040d785330a6e1bea793c53703593c960a981ae9e47081413d82749e43038413a4f1f821a041c0144f1d81c2081413a47bd8f7a12ca78dc6c10bce1be278cc1530a7206ba78bc6fd18113c562b3821e8e5b204c39647ed90261fb2789c6bf0db93c4640e87969e1f14e40d64f0d8fda204c3cc47b7905a1eda3b1c8230ec51ef676b87c88f731f443de47198e321ee2785c7bd0fa21dea784c79b0f8a1d3a769c4c31da61e5237ac6c10de93c1e003800109d60eb42a48f058f2e20743f04f0389863b4c3f44f018106366277fc55d0b551fe63fc85f69dfb0814138482b82da090a3ffc5f90ff320ac41687f88e371c6c3ff4efb86620baa77cc35104f13bde0aa815706ad3bd610282469de71afc1b785a70dbd3b7e1ba8ede8e773b8c1c7471d8e3a1cea778c16906ce0902585c35f06ba2c2a3b9c8230ee53bbe1d283a7093d3b6676c85fa9ddb15ec1114eeb8af61b4a774c2931dcf08141b383569dcb04040964ee39dae1e22770c3670492091c0b482869dbf0a3417547d590361d4a3c8c837071e1c7e38f87908e131c243ea84c29dbb1bb4419877190021dc23b5c82d0ed53b6e2fb86d31db31fec76bc82310413b56416882a9da7206c3ea44b787260e5e415882d0f0d0e561cb832f072912d625b848109693b4618c83750729) (ReplayFast.packedGroup 6 0x6c41258dd321523a8c8528e59037a429a854c1b10496374c0e290a79d1a3b141199092a14b06c46be8e8d047708ec11981811f5a131426382bb035a097400b81a904220bc41ab423b858a08ea851c3ad1e0a151a82dd05b1cb1428601d82ad02cd427e03182dd203942762348e1ca137142c0c150998d5e3b3284bc03d0796059c79a8fa8a12b0d9c77a50938a0206023cec79d0e2a059a125c24b1d19424682d8746847708ec0be508f80d23ffa846c043011d422629685010f3606ac0c18ee9030142162868182a097075c0369000a05f14340c0424b84963964816c1d701293ff611981809e6f146479b424b812a3f5c751824b205a38740d881eb03ba3b1472385191ec213b479b424b8496383c02f902d1c3a3f5c751902f1d7200ec8258e4709f206cc15681670e8e1f5404a81eb1d8a14647fe83cb032238cc75f8253202214c4764502fa05e391c825c1dd012940be8168e1d1fae3a8c2338ecb0562092c707805f007213dc0d981670e8e1f54817904b1d8940be8058ffd00d638ca816d02d1d7e01bc801502d8496383c03080411faa396480180951fae01ac0d881eb03ba3a8c7198ec51c8e13b480483cb08d23ae2804c2dd0325092e804809503d63b148178eb904960f541e5908c849740bc75c809503ba391c0f58ec50496079c75181d71cb240b484280411d8238747b0874720b64222846d0891d81422e03480908497144428c824b1cb142262128ebea10f104c22850858086010401f8e471c3a37ec7948fb90f3a17c438a8ec91d9a3a347b082631d46079c8335083807a3fba840c519037a064283fc59f0c4d09b613685331e4920b6136882ca0fb046c0144fb99f723ca283dc383061141e6275906d1e511ca625887290f9141de29b81aaa0eb04dc16a5073841a138a838c499086541be3f085428147158c0518210a0db3c142a14f6587f23d92835c3e9083141a61c28356a0cf183414350658a0a16a2831c4e70be6150a830c0631ff93f9e2758fe6a0bf04dc0545027877e17c4813505d8fbe416e7b88f8c9f9f145c1df84eb1f9d41663ef8548a0af13ac2a4505589ce17cc2a3505389d6064a084c10901fd414627485489e5300dc794504f9e0a0eaa3f3c11907811cd639a87e6a09b0d0c187504b83d602527e4c03b1f91412616e8f4ca08f01b40484eeb9dd638ea822c3e9083515360eb806d1dbd12e62a684b90a9541063ef8542a0531414818500787da02a27f8c3fb07593f4e354846e9f8710fc5544fb99e0a3d7a7d5cf5f09d600ec3f08f111fdd3d7e27585469eb714c47a54f4d9f1a3f4c7d34f2987f63d923d3c7a71f193bb624c84308f4f1e9c3ae81909dd738f40dd8e369dbf0984416c533035506b60ea81ac904701c47dd481d8a323ee236ec6bb0db9206e28c9028902f0d947d5481582a63ca2409c3651dd920061d090408feb01a481947dd85be205a3edc0671fe11f661cd8fc28fa3019c80347cf82923d323e2c6bb1eb51f0e2518eea8f831afc7af41638292058a0b3c14902cd0eae1cc83aa87630e641d8479386263b7a0cac14b03290f061cd83c08323052c0c8418f8296063a374c6bd0dd11bbe35e86ee8dd71af437546e78d7a1b9a368c6bb0da10f0e1cd83c28da71aec36946ed8d7a1bb204fc793013d1cf63c9873c892f1f4424b47af8fa21f3a3c2c7d10f5d1d163e887448e271e1438947358f0a1cd2387c7c50e1d1e963e287a48e5f1f1439747ad90021eb23d4c8010f511d7e400875e8e73200439c472990461ca2383c8230e0d1eae41187aa8eeb20b43ba47b58fea20523d9c8130f651cae40e872a88af206c22b400b9036002a261c7dd09851e063ed84c28eff1f6426144978f86125a394c7c1092d115e3da845686831e041a047078efe0d0204fc729013d002e383800a8e1f1c3c00547138e26002a28ec0610a393f7603590009f4f019c7ee463f82a23e9a279c6c30c7d059627981649f6b1b047da4f8d80ce3e327b0c1c11ec13d3e2968f4e8423055410846f38d821bca37bc6c10ded1be636086f88357054c0d541a982a606a20c2c1510309060e0a8818282ff05440bf418182a206020d3c153034d159636285648db71afc36d46d98d7e1b6236bc6bf0dad0a7e0ab829e82fb05440be46df8d7e1b7a1dcc3a107710c0e03b8302a08714d48084ff380e63fca7aec6c11eb93c6603d8f188ea30e843a8504188260ee281fc351069a0c1a81ec02909a606aa1dec51707363f3c1de4f278cb21c120c9c51902963c9c0c9424b80da054c0eb825f035509161228347049540ee2ec8626a07317b42a15035813203427f3c5151e4e0b62186c3a306193f5603690349e7b145c7f38f3d1f51105e28284168f3f0a1c77382888ea7052c28b839b1f521f7c40d87530f3e3f540c94ee987023ba281bc04501191d763c2875c9ffb06ec7fe4fe782961d4c7f38192a06b075c046503383ce0232818c3e9083940be022902d80d2023a7bfcf7f0a8d3f1e28b8fc6a057047c008808ca05306ec7c88f279efe1522181c15306063c9a813cfcb0a8d409629c8f4aa0470934068502182a60bd429b81a8a03f0fa421741ad82a606b40d582ed04b93e7e0a98f9e875f0e6427583ae878f0e8c03d8539078d40760a581929ffb052c28c8ffca037038c04541af80ee054c18181aea033145c1df4f0f82a6)) (q (ReplayFast.packedGroup 6 0x6f4854402f8496374c0688e59005e02e40da83af009a391a05cc23b0496374c70780571d9a3ae40198f0f01161c847b887230e5600bc0688e59026e37ec04c80b907f63b0400784231af93c3e1258dd31c1e038c6fd8137005d08ee7668eb9001e092c6e983d7079a08ea766c469005d3b2e3be876104450ebe01780d11cb2092c6e981b5037206f47238ea3217a3b12017c24b1ba6387401783ae846301240c0402f9c3a1ad47628e8d0496374c01780d11cb2383c007823101c6039c6fd8ec10c1e421c75c83d909d6003c228842307e63afc3cb83ac8463092c6e981210d6a3b141258dd301a239640de82310a323f6c75f800f1c6601e47ad4ec98c0e3b026becf8d1d7d1cc602690bc8e1713e484146378c6e0a7a2a5c1ab1dd21e6a206c07705e61e6a118c24b1ba60f4c1188ebe85db013428582cd030503460688e8c8463003c125854b1ba5034600785330496374c6be826101a206c40d581a9002e003420686091d8a07140e18ea31c8e0bc4176823106ae089c263c5630421103600782610a6606c40d4840d098e17a41c290670ded103600782610a6606c40d58077001a06a41258dd31afa103476281c503863a8c72382f105da42b2068c00f01a23b147ec8077081b38cc12590a51ba5064e1258dd3079a3ce42ab40d1801e383c1258dd301a2064c1ed83d304773b042118ebe8327003c13085330496374c02b8d7d081a37ec0c98e470062022c0738ec10c1e430c71980771e4a0bfc17c82370509064e00782610a66092c6e98d7d039a01240d5823b00ee3a8c0928e3281a3003c13085330496374c70780570e423dc40c98e47039a03422a5c3db08463b020c9c24b1ba6383c02b80310e461d240c98ea3216e3b2c7b0846b1c39064e1258dd30e423dc400782610a660754068c1ab00f63afc1e99018801f03440078e0e81a303447ef400fa1323b140c98e4709da3edc7668dfb1d92144c007824b1ba6432c206c02d00ae406a1d7c1271d45064e0c987250fca3edc84c8ec5001e3b2425c85f1075e3b021dfc1cf1e1d064e1258dd3219203447198fb70496374c7668dfb005a003c04580e3218d03467db824b1ba63b346fd802d21323b140078d7d00b2034472383bf0116048409282c501c638747518e0f1d1a01340ed818302fa08c4196814309ca089c16d835703260bb472c43bf9f6e3b2484c8ec50a26003c39287e5077e3b042f8854a875f0ebc2068eb8875f1c8c7888fb70496374c7668dfb005a42641d78ec4881b42647628ec90e4a1f947db8513001e1d44206870b0a911c9e0ed82c903051c2e84c8ec51afa13a47b18eca877f3a3439087311ee21f540688e470496374c02c8fb71d9a37ec0078ec9077e383c28e809901c602dc75f8e59219e14e40e6902303550efe3908f711f6e3b2484c8ec50a2610941df8ebe81a342647628ec9001e3edc27685130496374c7668dfb00b21c9c76080d11d7e15241cd814900b200b43f087df0fca1d247b887250f9e0f040458113015a1c2a393c02d0a2603a42f88727011503461258dd31d9a37ec7a290991d8a13b41258dd300b23edc7668dfb005a3b24289800f01161c8c39087250e921cc43f287cf0a8e084c74685eb084a383c04c80d1049a0a127dbcfb7213a38ca7dbcecd1bf64264762824b1ba60f6c76083d31d7e433476490110a72109472c8e0f00b6094c04c8fb72189427684c8ec50496374c1ec8eb902424272867d0991d8a3b241258dd300f601d472c90c51c1d43361258dd31e8b038c7a250cb8e4a1f942a450c980b2015c71990c7827e383a766c24b1ba604dc70e81271d461acc76650c38496374c09090c2a18b094c84050c3826e3872813c513204d430609b90bf9c3a20061258dd302423f7a025c04b100110a6214849ea17b078c28090bb858e060a85bc2af216d42e627c83ac816f147c01680e3016d42de27b8166a16b0ab453c50b3879a0efa7f8c4f91fe142c61f58564a14f14ac2ab508985260c227f9c24b1ba604947efc13f1c653e0e16e8a88835b01ec0d64f3989fe3ae23d1c51f00b6039c05bc25301163e0c0c8400f9d92092c6e980b721123b1400787a31bf60124859400f801a0044007824b1ba63a3479c8eb907ae3f7c30f8ec09e73092c6e98f3921653f7e0d8824b1ba60f3475f852b0d6a155c7518501037e391a3d1ce8d21123b14006824b1ba61e8c8584f45884a383a3d1c24b1ba63fcc7a28e0f049a015c04c80e30f463afc1258dd31fbe38cc852c125214d422600681b10496374c0de81c5038639647518e8d1c8e014402680491d7238746fd83d921123afc02e90a51c660bcc0d3824d04be383c04c80e30f45429612581211ba542261258dd3038a3a8c0de8e5903623c3c0908e32816f3b248528dfb016e092c0448dd2816f092c6e980b71d8a4224859ce47037e429a844c1b10496374c6be850103060b147199089216339640dc90a6a11301dc84442c58496374c09281211d460b1c70e40b78496374c041802d036235f40de81c5038639647518e8d1c8e0b1403d807700e63afc7198e0f0242026428e8e1d0f420b1c395817d042602da162c231035a13140c181810576089c12e835705e2069a118c231058a05f2857c539035542b60c18181058a42ae1138356a14b092c6e990a51c8e070c0df90a99d8a429e35a8ea2a14b) (ReplayFast.packedGroup 6 0xd9c13e817722a708141215151816a43722e9c5cd0ba6138a8a7c37f1c1d3d5635e8f54a2370f2c88d5027879e409a881c519220543961af90e4835b14e40d6509789f2425a7dcc3d51f7102de02f80b69f9f0f2c7e750fb8cc243ea766c37f1d9940a61f49028a073144c81c50f789d243da88bc4f7222d42ce02e90b29c470d9c71150c580b643127f8c0351fe1115e1cf8456813f04d404f482d86fa20b2898c36b226142e601e90b88de314bc378461383b2184a017c067005d05fe285817e8fb301943ec473b8e763d9a88cc2c3223140be028902e832707940c9463f80a218fa8a6c13d08da3aea8a5c4a1087e12ca811d02304394526086813ca1f70a4c08790fa9f47065c7d1482d895620b28a3c6830d12439a8a2c35d0719450e1c380e10289450629a8f4aa27f12a42585029a052106a89ec20506da090412180c3017e00a40cc81ef03da17f403482729c3b0a5470e45d78bae44ee3808f5ca2733b5437686e9091e0b8c3be4efb9df60e3289bc4b11ea61baa162c381058944d61bc8e0ea2670e2c37b51318cb61b62897c5d51eb944b61a8834502d2090a70ec27104ea028470e4d9386ce0cac0b48d931c451bce2f086850de53e5e0398f96a257169c78951298bb6138a893c44f2061449632884e286031a1418045cf87163d7437b85cf0601448e1679121820a3e4a88fc38b0289447628190f8a23713ac7988fa8a23303dc31b508180b6420281cc4e7207137fe0358f3a9bfb37f46ff81b51b1d445e1598166a04f019c813511583b60b4a7bfcf7f0321444e20885a89e1313e4784511180d210c23d3c0670f4d3c2601e8f089f1f00747c74f09875a3c247b647a78a4a1e9a850c4f921413f367e69050a21f13ac1d646f18aba1bc42ff85e8a21b1ef4369510b88221d42884c049221143f602884d6a01b202c32547118e224032309c6130a5a43f2884c507047e0602853c61309f6429a26bc23509ad1c9e2858726a20f1ad416945578a02187c0ef8556a20b032c218510389ce06f42a350af80f642ba880c7650f1943fe3be87c6a1fb13ec2ab50fb864e0b4a332c04d0cc90f0602e83c0a1f315747c250f78a2a152287ac50508220ee2879c4cf0b6143c638a84c2a1df0b7c53b50ed8bda1512875c50b08dd43a620083d907591f061b587c082ff0b240bf50e78b16165c27150e589463b02871c7031fbd1626381837121a63c4c3268588a1c30dd4173877987221de43c550df82aa054c1374665859a09da2cac20b04e916262ca858909c5195632a866509c5437604180f0a1b7129c2548c049ec70dc435f859b089e0fa436f8f630831436639e87d2810f021c0784225818a04f2110c2250666088286ac27f21a9435e2278ff89d770fa420f4eb39d66373c1e68ebaa1ab065c13950d386e21b6a868c35d1fe509de285818484e709dc1a682728f8b12843de87c4a19f166c20c50cd832e0c2a865c38f21930e5c37550c784ea075413c50c38ed60952860c537035142fe0fd8816a17b01cc0d350ada00a10d2812d043204a0c1a854c3f101514296055821c89af141c0c044d189a2135a84ec4a50da542667208e8f210f141c0bf5067816a102282dc4810da5408e19e82b6a037142c28386de9fe707ec1114fdf86e23c4a7edc4a50f893f662da86ec9f6f044423c4f7d83423e8a7a2c70f0f013cf62cc858d09c53ce61bc86ea9e1f0c744104f0b8a0616a23a9c75308f136566d185f7091636543fd4ecd8b7e1bb2764c29305a53b160ce83049d830e3c75fcee30da53ae678582ea9d4714cc0d44e8d9daa1bb272cc29908b603fa723c1b51c9938ce28381829c4705a41684e1d80e600a2707c5bf1b4537ee22186dc9ba71ebc2564da38ff21bb26cac7ab0811364e1a882429afb117c24f482d8cee1baa400c28d05691ee6146877c8ea71ee441a472b8f0a209a391c50b02fd0d0641287ad081105f6026817c858b065c137426d8a0205fa02cc05904da019c0328d9284db01646d180631b29016602c805b00ba388a0c9c50100860602007c00f1d1900be2928190801f003c0c981e91d463fcc01740b981ee0a7a007c00f0172391a125c07304d902e674681930496374c0ed8ea3024a1c8c719400f8496374c76282c51d7e0f4c28b8031017200bc00784271efa3b0407490c11bf50b16017842d001d064e017800f085a064a11dc2590ee20d020c9c24b1ba608ec7238031001e00bc05c82c503261d1c7b682131d1a098c141419383263afa162c00f005e08ec72384ed1d8a3a341318609050d064e162802f001e092c6e9842d1d7e0f4c762800f0a4e092c6e983d11d92064a11dc02f001e092c6e9823b085a3afc1e983d11d8a3b042938501075f181c2ab423b801e00bc11d842d1d7d08ee11d8e1d100200ba11dc23b1d8a013485e83af0e4704fc01742c5801e00bc068905a847700bc11d82c51fbd08ee01787231c6642fc11d824b1ba6003c01780d11cb2016c05c804d01ea060c2728f3c8e47092c6e9800f005e034472c805b0172048470e804d0e4508ee1258dd3001e00bc0688e5900b602e4006807500e23afc719823b1d8a0f4c1628723830613943a947218a1a012a1d7c00f005e034472c8e3301724124751423b805e01c4719800d0a020b140c140b9805e003c0d880d101723962068c073105902e61258dd30372))) (q (q (ReplayFast.packedGroup 6 0x1e1c3c4878d0f163b5439c875f0f521d0c0d482bb24de02547519271967e472e4168b649d47020c76b83671d462f0c5ea84ab0dd604c4097810108e645f45e684a5087a1b4c078840107b93a8e41681890392306c3598da51d463c648e5503b9d4640ea820c709208149be8dc92651b770e343c38ed503590aee8dc835f24ca0e343c5874306ce36ec04180951b7e369c7a3860d1b7249c49378b57087a04c415d8b5ca4e32f0c21e813105762f32937cdbf1b4e3d1c0c4903b1b4136ee93291b906be0e343c38ed5035206b6546882d156d06a604a91b906be49941c6878d0ebe06b46dd808323762dc45f08c25031207246cf8ea31e3206a40d390bd21ae36ac262800d07720f2c6d4526d812a369c30ec083010a2a9a0d6c09523720d7c932838d0f1a1d7c30e8dbb010606b215dc10122f906b61b382bb16e22f84612818903921acc63e8da5035a3a8c8e5c1a9034e42f46e684c5001a435c1e583b91b8d40ee78c90bd08690aee360838b246e1c047ae82bb1b4a18246ce81b71ba136ee8dd8ac08c3b499404a926d010636fc30b861d1b76198481d4dbb8c3a36ec6358367071648dc6d081b71b36089c11991cb06ad49b655380851b7e3d1c6dc843d22fe2aba926c293243e3ba4361924ca4d70c641c8526984aa0cf4173526780820b3a932c32306322a327c4cf890c95498e1c58814a4c31e2479f525f852a03d4167525da45e2f7a8aec31922b9496e0428c24a4b30d7c36852578cb61c0c869520b9cce38ec10b920a845b08b41ab52558bb23c82898c59d0e0644c28bbc44f22ed494e2288e9ea4a337bc0718e08a49f110c2df85f685d30ba4374524d85263ba41c086c522dd4816902821ca24b485489282d4a2d70d9c8b582cea497038c6df45e38bc617748e352498afa30da923c65f02e20b522e7c59f048917267ae85c90b9d48a6868835d0ec648a2922c4431859490e1068564810f10f4043520b9a1a342c90582cea483110c61b523fa20243427dbc66b1f6d18ce7778632a47b05bc167523b82de0b5291cc15905a147ce1c485e304e214dc8cf4815902a47cc8cf523787163a8c40a919ea46b1b0435f8c50a467175437c52318dfe3c6a917cabf03122dba70ec34b06a23872913c5d9244d48b624c841ea457155431252298f120e4a913c0e121ad48960ab91cea41f0d9c13d920ea4472af484e8aaea3ab179c8ea52218d8a08241ab521f86ce05dc32f82d0a27344e412b521da3ea435a90dd1c101dd483e0b4920ea14b0da435d87630e0e0a2c85252198af607ec10f521786ce0d5c16781751f2548560bb865f05a942961678159214a04f2909c55505054846088911f23eb03748fa520f859e0b5489686410ace1b3a906c555050205a40f7520b85161df2174c33d049e0ba2904c2951dcd405e06d90169caf395c71782dd1d3d481e0858224a40b056416752038196447a900c10f059d47fe0618028a3fb18b43885159850639ba116c367045a45628fdc2490c2e09028fcc0770355430e1bb8f3f03f6430c3c34f0d9e1a161a8fbc105021600a27cdc3691f3547ae56891eb15dd47d606b8028902b06bc40a8073223d47a636085a50b2647a28f9c24b102a47c603b8144a3df198471151ed86322f328f5c189062e392a8f4ceef0601479e1a8834705a11c463888fc8a3cb0b44169804d0301478e1ba8392a3c322ec45f84e2a3bf0c6457751dd86322f728edc9a71356138a8ecc57b161d475e61a9187163547561c4919f040a03848a18f23060609e28e9c367021e04f411f82d4a3a3310484e8c2c8acb0fbc2b251cf852a00a28e6c20506ce031c773824923970afc09e51c98bba178c1c486c11dde471e1b38ee71dee0a5c271463986d23bdc77784e3052e18e48e2c35707d6127a8e1c0ab0279464e88482d68d1b1a348c951c18e3a1e3a345c271237a09d21f6c36905261a2a1f5c3eb07da0842345c3890d821a3434590739dee41cc1ab40a781460844053841ca37f012484951b986ee46e28dec0730f3546ee380912ea3730dd459f51b7821e0b5a8dac29706ad468e1b391a2a1573bbc7c942bb86ce0aec85551b3803e047a8d8c0cb235f04440a251ad80d2447a8d5c06d034d44860859120a3530d9c09e82bd1dcd469e0638c34a34b029410851a384860aec1ab51a186220e543c3876b05122c6c55e8bdd16da0dd40fd81892332095c34e85b5233f0e2c37d519d8c96202c3bf519b821e04f28ccce53204244ca8cbc13705ad46562f184e2a3271a2c27151919e360a128b0c58322c1463e3438f50a31b3d4434e8f1aa3170db40638246a313031c818518786be3f6c40b8829066e461638f8392a3070e0c1ab5181850205a489682ce9ffb01247fe4ed98af2110c76c909ca2ff0d9c087917d818e04f284ec579213945de0559030a077302c19183950f161d0c3c6875f0e72020c1b3917717c245f40c4903b16e145f60e3815922f70b548bcc101026145de1498f9aa12b16d412b503b84fa425405580f1087240ea8bac36921f545ce08782d4a2e30c8c1ca516f89c6458c0d18306a2db05c4271516b86a209228b4c57b1d1d459e1228249040a0a1a8b2c1590441458e341868909c5458605a8222a2bf056414582d0a2bb0a4c5f0515b84b21dac3c35159826e0b3a2e5c5cb0ba2138a83dc29320f5455e0b481f6a2ab) (ReplayFast.packedGroup 6 0xd4410382cf021604146ff91ad005149f6360836706ae0a54911911f0e7b301c4a4894d02d2032c034927501de1cf440185f70ace3b84727c0c31c9d49d62248beca42305a43489172a3df06a46058b4d22662ffc5dd8281180e05a408c921123dd48de0428beca42305a40d8836704260a840f59211246b497c91152119c4a0634908522380d6047a908cf5d223e38c470f84ed02c61d243f085490892109c72b51ef8d3e07ca8e4c1a91811471e01f8240a3330384137512580ee3b7a710ce21205701ac8154efb8022047a762c1a304e1394636191c69c9f0d9c09b80bf239e0b3a39fcef1017e47fa0e4c2931c460d9c90f86510a7d06a60d4832b0391192629e85f8835b1cfc3a187750f163bea0d4c1ad039226cc4d7836703520c645ef82931c46487c32883830a7f48842719163033e0c1a114c11d1d8906a60d681a9010a308a0d4c1a9035a31341ca878b0e861e3439c81c902d206c410982a1045239bc6df8e4503d6075c7508e5509da14640b1874b0e921cb43f08549089203c40778e9f013200d422883f3017908a60d681c902d206a44d989af0e0a08a416a8691233e17842ed9124845326cc4d78101021604149088128839306a40d6822923922dbc1bb8abf06460e543c3878d0ed61d7c1438b6f157e020c62689b1135a0a84193925d038e072429f84ed0c921c148d34649a46e466434e86a71ca2467c727862d0b6a192412b880504061c228e4c1ad157e0c8c1ca87871daa08a41938bdf24f206b455f8323035231341ca878b0e861e3439c8083136626bc1b3923518a20e2490491c922fa30dc22191c301e1473617585e38eea1cfa114c1ad157e0c8c0d483950f0e3b540418229136626bc9268bdf24f206b44d989af249a2f7c1ba878b0e861e3439c87870eea0c8c04181a9189a0d9c91a8c5107123b9c904828b239245f490a8c37088603bc065911f02220bac335919f0712178a8e4c101021604a480b881484532afc19182871b4e49f411442bd8d0e44ca114d25d2356392a0d6d1cd065647241bc835f239a0c441c887891dae1e1c76a81a90dc21c1411483272446427415e808303590af61c38367057a349c8f78c7c857b0c9c1b383871dce0af48be8bcd105a30b2911c37906be0c441c887871daa2f74907c82d188147be8cd80c31fba1fd40a251cda3920de4114835f239a47bc8c2d185105147be087920ea39b08a48e692650e9a49341918898a39b0d7c8e4837903520e4c3c48ed70dc21c1411491cd0106488c06380e11bea038c70651cd86ce47346df51e9810636fa8e6d19b1fba450a8e4d1c906564724188822906be06a404a83950f123b5c8e6909d24ea020c8c68705187231f40638387235147361938311072a1e2476b87870eea0d7c1b38c4f17ba1b041c483751dce0a2c15e917d25023d428e4c229040a06a41b391c902d209ec1218ef1018e030c7b484fb0b52136426d855d1c3a47ba8e4c229239220a438f91cd0729472611491c9239b49943a68ee9249a1b044db51c983520254114835f2506427493a80831b7e31ac38291c9182a11442248db8a3930d9c1c48ef7239a47a42d291c9233d4a1e2b385faa507025455e8661010645cc6d383670466466a92ac083244508a6114832b24a949fe93b80f0a4df2af45b68bdd242f020c0c491a79b6646ac72943fd89563b32114c22903521b8438283671b2605a493781a906be08a41bc83930f123b5c37087051b2605a43c38ed507fa477418c909d167e47b476680c7090249fa1fece6f02d20d7c1bc83930f123b5c3c38ed506ce45fc087919b08a20b5411c8e9f0c823a9436883fd0902469c7668b5c9b270d9c1438d271cde49943a6838305263bdc1ab921f0412458c184811d0236485c0858f9284530d9c92a816904520a4c1929200845306a41af91b9045247741c987891dae42748bf91ec902b044488f422983524954114832b02d239bc382838b102a07bc35191d31b2508a692a832b237206a41af838d0f161d0c3c48ed724aa05a41b38229250601f492d80850d8230844b5896f213a0e2c60a881506ae031c0f982971dc2154c2a785938b26138a114c3670452466a941c16925054a161728128a50719848bd52818cd60bac08c91d0a4ff1b4c36885670c82479c770525586ce495487d9264a4ab06a41439255064e49f61498e6f1a1e1c141c286870df60c241838533023a152a92ac1a9072a1e2476b8095050e0d7c35d91b924da49540fc92750106319c6d987070e0a1ac434e92371b5e36c46cf82e317ba15045e15275a2fe488a92ac1a9050e0e543c48ed706be495491180830d6636ca92ac36722fa031c1638240a2ab16648aa474d8646226a0d4c1a90b0b09f410284bd870e495225dc0c3048106a62f5836704260a840d489af136649f40d8816905020cac2aa920d03ee01b425d831924ea2f7a25dce3b1cca13b40b1874b0e9a1d243f6880b0fc2151425d84bd0a22145428985850c923c947368e691cce39ac341911ca4fb06a455f832306ce0e543c38ed52376314487d927b97be49e64168c42a4ef02ac8cd52758526067c71182cf0ca2042c0828f3d1f26090a0d4c1a9050205a41b3832b0aaa48340fb806d011e49ce06180411de20d44167526f852648020d4c36721f606a2751c06902890aee088830e83530d7c8dc9265071a)) (q (ReplayFast.packedGroup 6 0x8fc35f822d0daa463472b8e5c845b0d9c15f822d06a20b0412142bf86ce0914166813c847f1afc1b386df232e0d4411f91bd05a908fe1b382bf047d465e1b38357045e0b428c6d18d02c63f7c2ce8d928c671afc8998f5d0a5e18ca8c6d11d15362d3472b8f1ca23b0d2c0b190c18cb63e6a810c0e31b4d3c7693a8bba9dc31674751c6670dbd08fe11f813c9ca30a4c3338e229c6b020c6ed4dd79f823a8c0464d979b66394c0da8e408e7f36640db8d9e8acb04448a1454b86ce05d425d42f186ce05d48e341a98a6617a20b1c163070e06a20e4c0bf015106a60b1838b02c606a40e4854b05e20cac5dd8c0b153640840d391ab00ee020c2b2454b839206a40b1854b06ce0d2c0b482cf1c46302c5a6894d069a487c3288141026e3bc4124828103ae43e460387050b7e3a9c6eb81251c69152e0e481a91816058c2a58a9b06963b84041838302822eec86085659b2e2ffa2a5c1a90392058c54d927301060e0c6d3831b177507260e4832b0352058c0e483831536025493e43ef820204a20e4c1c902d2058c1b3834b240107260d48b4d02c62a6c1c181c8833b3cf42b284e282c7152c1f7819d035225244a68163040a0d9c78e8533234639448a184c902ee103403b824304821cfc88e91969e3b058c1f78f1c9b2f19dc08c8d968a9706a40b1819d07de46343608949129a152c77381990e7d46360d48949129a058c92683ef02c6081425e83ef02c608140d48bbb242209d4382819d231a2a6c18d8e6ea31b14cc4a4894d040a0d9c0b481990486157439f921f1ca10fbe0b183ef033a097c8c682f3028946360b181a907de067412f826104f625244a69005228610dc03b849d07e246a490491fe87df06740b1825f04c209ec1f7911f0606467a1f7c1a902c609ec54d819d04fa25244a691c906ce1c141f7829303463ba491086c309c63b848f7912087df09ec802827d0e0a301c54d825f04c225244a6914300ee10dc947879b093a0fc41f78bf7098a14b490485790b5200a47528ec702ea0704724419d82c608140ce91988f3f179c13c419d82c606748c6879ea5033d7434e919e8f3f06a40b1827d033a302c38292930b6a1e7c1be832717751e7e0d4816304fa301c13d8a9b23920d9c8a180830f3e2fdc8be80c7021646a490acfc118f91e7e2528579088617dc6d187fb09161eac93b8408833b058c0ce928103524a5472e81a91776058c13e827b153625244a68083063634fc6df879f052e450c2ef85e500d6138c7f69214a52b058c949c2052507038413c52818352058c13e8705129225342f386c12412081413c919f01b6035480b869102164a0a8d1c6c50aba468a933c5e71ea214dc34551bd826e0902728ce511f09152e10286c123e63ba42a591bd00ee447a908c0e102c537261e58dc89c070a4c182419d840a46620b1c19d02c60cac93341638352058c0ce8b4d242206c41938bbb0106380a908c1a9033a0cac54d51ad80d646b239fc351052a1cfa767c0832502376a701c0951bb706246cf419d82c606a41b3894d12924a4c72b81691bb60a4c0ce82cf0216380a6edc1a902c64a4c72b81692422376a72bcecf23e20a4c4a4894d035614dc72b8308a52706a49498bbb1cbb0a4c1828949129a3972949c163252605a40f69211a42206a44a4894d2502380e0b483671c054a4e0d48b4d02c649d454d5123a3ea0512701ce4f1de20d448914ddb83ee14b48f88f249b1f363c6ed80e91c0547be1b391eea52331a468781c51a2d47c603991f09b5b363c6c480e51b594a3e1f48436a51b127421b527380da49ca945c6a305a94a266878cf5037231a2941c36705aa0b4c0ba91cea50301ac751527583120c6c725527386ce3fb4800808d02ea0b3c1a88240a42305a41b3927282c7058c90881d524cf0c9c767521182c60c9c93392110352058c93a927d81062d345dd81890d66369293ac09524cf0cac0b1521183522a6a8f7c17709fa0b42894cd3f1aee070467951219a7e35dc0e28c7ca17b0d5c24e80a89f2f492c6fa46f98de644a437c4f19857e0d5a71cc17505a91cf672a8da5037e38e20b1c1a902c625244a6873d1d9e0a4c78c83090a6e06ac03981449e330a4c72e4ee186ce3f540ba92669d9f069c85e91f08e7b06a44a4894d0e7a0a4c1828e5d823a395e08d83671bb23e4c0148357017e127409f80a89bb30d9c0ba810b059d1cf60d48163169a2a6c0e4c083177602540c4831b1b41058e39e81d703b206a41408c07169a25340b481b106ce072460587050b7e058c149819d033e0b3c91085e91b0644841ab4163980e2d3460585bf1296251c10982a117763c6472b92371ba2375c6ce8dcd1bb213b429985e90a2e19bc0b1855921e1395e0d78f97028907264a4894d0392498a3ffc2930d0e0c1a39ec1a9129225340e481a9246e0a048f786e10e0a06a46038b4d0b7e2eec1bd81690e7a07cc6df8da50a7a0b7c5f686e908921ffa39ec28123de1b8438281a9180e2d342df8bbb0e7a395c7678ea705be397272bc7051776301c0b48367246a051421392751cad1cf66038b4d0b7e2eec0b483670e7a3a9c72e82dd246a38d239ecc07169a16fc3708949129a05a429785e904121574770873d1c9e01ac0a251ef8352302c8f781a9246e06a490886fb0b6a0a040b4927d03e61a8c8b9527d929225340b4836724fa) (q (ReplayFast.packedGroup 6 0x321c31c8163050a3c542bd836503f61aec1b492632336391c78e80ab0da6204c24487610ec649847704f1d86ca07ec1b4882510521d9438f881324323cfc05581591e3a04f454d810b03da42968d6808e9e2b18e40fd8369180e3cfc1bb87891e2a43ec8ee4f15984202141b28d0b1b4e42948d6810b011d18e60b1836916362bf479f8b090f1a11240428638990f058c5688b6f067e2db41b28369169a2d5c2248085190e43ec8cc4c8786d2205e3c686398e7249fa19fc1ad0e02083e0d68705041e0cfc628836922b2058c1bf8c09163a0d741c987871daa49e219fc20f067e07ec40b8639181630e479f83770f121d8c33083651e2a45746434639a2ea083c19f8fa103f6205c1b283690cc2466c0878f9b01560b540ab8353052a05640248eef043a47d43b186390f1245a231cc36503f61aec0a286390ec21e1c8d18bf7089e3c542d9829505d145a68d18bba9f430d2c723c6611f3518e676a9139105a16d486b8c2c867f0da487d833e846341d411882ce867f083c0b18b1f15de2bf479f87871daa20b4589420f86d243ec5b7816315a20d945a68b71167e0df41c987871daa472a0d6c369041e1b040d68fdf07163d7477b855d0c6506b610782bd1f4218e45b783771366083c0b1833f050a44cc3358f5d06d21b041c58ef724c62f7c2ed83010632310c7258119245e06b47234639a31a083c0b18f5d226614bc1c586c106d2176c31c91690526043c83a5169841e3e840b1833f050a3d74899852f22d205c42a98f24a31b083c15e8163041e3e8419f8285231a461c8f68e6ea31b39bc15e91dea2d30a0c932926ca0eb0b3c28582d29f43083c0b1833f1eba0a1457e8fa11dfe140c28391729f4330248b48c06867f44bc107c7c102c60da48f78661041e31446058b1f06ee07ec19f8c0b18a20d7c35d8b1f050a313c6928d27072639bc2bd87870f120c643be876317c20a2c71ec38323910cfe0b18b1f03f60ddc19f8c8786be1aec0b18b1f06d20e343c48763190e45840558c39027a113c1f48f15208a0d4c7d2433f86d20c6487d8be0841f47bc1bf86bd0cc2058c10782851a4a0cfc71e81fb06ba0e4c3c3877d05163e6a71ecb1d1e7e1e1c76a9196867f302457e8c0705f716fc8ff8fa11d21083e8f7866105f6058c107835d03f60dfc35e8369067e26bc4d99205071a1e243b18c87015602d48e18c37021604142278f1523ea40a414b8e3c990f1d8c1b4918d043a321c0ac9074a40b0da418c9159a1f62f7a19fc35d03f60dfc35e81632346461c3c387891daa1d8c19f8e6f1a7a0a0c38381b105163c548ac433f86ba468c3c487630f0e3b5419191591e2a055c1a982931dde0cfc9324f1586d20b4490081591e2a449a8accaaf0aaa1adc33586eb095630b217dd1ef0cc225244a68c0902c6083c17d9205067e4562902cc09217e2fda17dc949129a0da40b182fb17ee113c19f8a9b06362eec14982d323ca04dc814433f86d2043c16a82d3248e05bc14b82950b96487217dc36503f60dfc35e80b5094a160c7cd828b092a10f45f642e980f2047a107cafd163a0d7c8d187870f120dfc76a88bb117e2bf435e836905d2083c7378d3d05061c1c2aa828b0d6e0b44169866b009a073408286e91caa47d41298e0c841f22ec45f836923be0c8c902829314d2479c1698555045201340b881050d6e00a4107916285d30dfc76a8afd0d7a0da40fc833d067e481469f8e6f0506155435b866b0dd20ba41278aef05f63952902c8bb117e0da48ef8323052629a416882d304520134082813723ea42a4014520186d202ac09b9204a3ff15ec2df8e8f1dfe3a428f7cb710cc247ba114c383045147be5a6816315a20d748d187871daa1e243b1836923fe49dc0b18ad1169a0d748f7821d02b2479a8ffc16315a22d341ae91a30f0e3b541b481f924ee47be5a6836923de37d464c8319167e460e1499182a3df0da409b82d3052649c28c6c763231a1c1a8e4c2d106ae05640fc821ea2db043c7cd82d5052e45b2723c171248e154c0808e469b230fa46c851c785a2141c8f2515fa2be087a8dec083157d3c960f781f700da3c923c2c36924ed12561118ecb0ece12543c28408a357141c77f51a982e20b4289cc37f0ed644e28d1c379072546668dc926b167d3d160c6818b1e890ba61bd8ed50eea0ba43be51979636447458f518d851648e410e511d87fa2c4a855c08302513b9e34383089dc30a2c149877d06f62eea72ec6bd0d76314272bc44f0c5318a490986229c9f020c53a4e4d889203c2723c1f300fa04aa71ec5cb21ad38de1bd837f17c1365622785550c55364e0e08e4c9b23142420c422d81d236420b1c22d0656058c1b38d9323a61b7a6c9c66702c51f8e39c80f08e7f110c1bf85bf1b291b5629e81f28cab401421b422d82c6196c86986b304590b361668e3d1c8e36ba166c73f037a070c71b42bf823a046c855423f8fda1f8a116c163057e08b411f83670cb61b7c11a82d50216058c35f83671dee08149048ee7052e196c36f85a30b2208e477784e3202e42a42f28029034b069413c423f82c60d9c11f822c857f058c1168367070e08fe7708286845b0afc0b186bf06ce0b347738ef7047e0b0c160813d1dde1afc1168591040a152c90490171c9e19540d2826e859b0e1c15fd11d02c61afc11f822d0b3a1b546c98163223a) (ReplayFast.packedGroup 6 0xe4c3c587430cc20cac18c8dbf03ba45ea6d6c1ad12922534195838701c219840878e4705aa491c1a88ab7852e073471e82788fc72bf46038bf706ca02d484e84430fc6209239bc16f035a058c14485d70e6e36b46dd925b24ca0e543c38ed5105a020c55b473782de058c1448e0324ca1cda701c16f02c60a245dd8a9b06361cda40bc20b0182401a39bc1ad2286489c08888171c061cdc54d4e03872a380c3c5481786d2058c57e8b0f16120e5421e88168e6f2fdc5f680b5010e1cdc701c743025d37a60418abc8cd310542d743ed81c20fb20b7c16f0d6605bc195861d02de36cc195809487db176413942c1a15a09ca0b7c1ad02c60da40b78293070239ac16089af13663b3c34542c182de06b40b182c10d1619a43608eef07da1a2e345829305c20e041b482d30216041409b8815099647947d1813f058a0d5477748158052405c10590bc8cd30a4c17086690d160d7c320881513760de48d187870f123b5476b86cf0da215ec24089ab0dda16d46f49074902b0a4c1b483811cd63b3a345c38102a6437c09f8e028cd30da41c082931cd622fc45d868b04163b3c334468b917622fc1c082931cd6376c1ab8d0f064629a476791a922dd0b060b781ad02c60a4c1708949129a0da41c08e6b1d9e0b4c168810b020a405c014820b05810b8608e8f7c85830e041ab82c504de2a6c84981a1011a4a420b7c1ad22be05bc5ef8c0906320ef42f382c08587061c08882e68583058c0d6915f02de2c746048bdf06ea0d7418c91450f0e0b841608351077a47cc14b89b3135e435434542c186d20b0c1608e1d24150ef63828e6e85c305bc6048bdf06ea058c58e8319228a1e2c3a187890ec6342c6878d0d06ba26cc4d790d506d206b41ab81f904161c1c9008de7238604040858105202e00a470080e31b4e04a403682e11c9505be86a81ad1c8e05bc2f383511e4206b20b7d0d522be391c0b78163035a198478a83510e0a463473785af24ca0cfc8ae8f6882df058c0d686611e2a0d7c1a8828b077a2bbc0b7826f1cde061c382881521c13c5614a835102ae2bf45dd8c070af63c544a687051cde3a3c18d85af15360cfc80b8f6984ea46ac77f85531ed138768b484d90586055c1b485af0a060cfc77f8e1d02793c562f3894d1e29465e7ae8691233d46363828e6f1d1e15ec8ee51698a0616aa8afce4706a212f40d6515d852a0d4c0ab833f21f73bbc80b417b821605ec16a416f852a055c45f901702160b540b7804321f53c561a88271052e055c78a92668d173c5434551598f221bb287dc3bd1b62369a86ac387035919a68fb82d287db3d4433483eca12b05540a98270a0fb399c71d821b1bcd41d61b4919b0463043c1184fe3859e41d40c04fa18a0e16aa78ece6b05a205c48ed4f159e2a0d4414a8275202e042c91d4f1586d237b473582d305a204140b8901709c6066c1394ee18cee1bba767c2930cbe19448b74e6b8d8a3f8a71ec5df0bca138a71bc66f0cea467271ac1f904e937fe08e907c8f370d4407091430f3601dc1374de99f4604fc86a4ddb8d8646d2023c04700920b523cdc27504de14cc3cd44c7814a131a6ddc083153536c60418a689b5b020c5464d8fa39a04ba633cdad1b1e038c0738de88c673f7c319855d1eb9083e32d86fd21a506b60d6820f0cb61acc869420f835a0c9c1074ad18222480a378c369214a042c01f813c867f0da4903420f867e498c1c5816306d206b41958283041e2dbc55f925d17be020c7678d9f1fda40048e18de2841f058c0d6832b05060cfc93183110d760254378820f06be46e41c687870f121d8c56881fb0c3a367c6338db30efa1a7435887011b6236bc8d082e3243206dc5464ad1812a2bbc534861d1bb5083e1078bba8de30c445688b4d14ea2d5c1b291b9071a1e3438d91bb25022db42da857b0a8217d219fc1ad0d66058c0d6832b05060cfc55f925d1bfd0cfe3788163035a0cac19f8e3706220d9471a8a9b1b762b0271ac163035a0cac14180831c0f02546d94dff8106469a19fc28315de485c534420f9c6a2a6a0d6c20f067e1bf40d64ded86d2042c91e43bda3be2bf219fc36921f637fc19f81fb041e0da432d86df0ace058c0d68703050a38dc1de8c0b17c20d7431c83190f0e1e246868d0b0ec6457c3be43bd83f6083c1b4865b0dbe159c0b181ad0e060a1435f86bd1f420ef41ae86390f0e1e2476a876323920a2c383848f1a163b348ee43bd86d2196c36f8c072336159c055813705aa056411087611daa0ff45ff433f9bfe083c1b4865b0dbe159c0b181ad0e060a1435f88bf11762c7c57e8b1b06fe16fc1de829307060b4c8e3835705a22c4c0858105026e08a40b884ab00520cfc6d180a51bda039470343bd963e2c6c2df856715de477c7688e6b1cd21e1c3c6855d035217a429385311daa1c6c8f58e651cc20ff42fb84e908920ef26ffc20f06d2196c36f856702c61afc5688b71169a0de41ae86390f121d8c3788c87852638f2378c163169a2dc456883790c721e1c76a92708c730d741c9433f8ac213443788f85207d083e0d68163041e0cfc64382850c722c7460481fb06ee0d741c987870f121dac1c58dff0d0e1ffc37d8187212937fe3b1835d06d2498c5ef83191a16392c686870724ba0a2c17182e1240239b47138de70d32470c6ff81f48c730da487d820f067e))))) (q (q (q (ReplayFast.packedGroup 6 0x302c5a685bf129225341c18329213648141a987f8a137360c3fcc36d22fa1f8e1f4846085f70bec60580471712450c08887e322f62eec146909b17fd1f8e07091431812301c57e857b129225341c18329032e047408d8bff09561fe491b87e28ff3205c0148f1f018a0ed409e9045068a0d1c21c830704f219ac2da87f90dcd0bee57e8c09180e302c5a6828505f547666d68c37163a15f46264dad9b5a15e48ec4dad9b5a2c6a895c36f22554a4e1b7864d0db549fe1b78356a4fb0ca4183477986261de293cc5070b5149ce1c292730bb61bea93bc6870df549d618a82ea8f730dec3dc527389c61a342f086faa4db05ac80b526b8b4e1c32933c10105690a7614d830684d709ac0cc829d005109a6102826903360a7479e526584f6065c1c08efc9dc30de48ac481986fa3b8433b811910314976146925ca1bf0e1c07090dea4c3023c0f6525d8626438214ec6c3053a0d5a92dc32924b5137626e8027053d496e8b18dff2199477e08891dea4970a3487d523d979a2f7484e8bdea47709ec10280e105893b862558ee0a4731964779522f86c6427290ec66b0dd612ac5b2423f847e161a909d2131755485e2138144a4270c7c6045211a3ca2ea28b7c33d051645ba902c4d124424812907c4c50bd1482e08c909aa40f0a6418452058bd2131429f52039daa31341fe8c42a4030dfc37586e9095616fc6204793a286044458986770f2547fe9078c4ea3e70dd41bc8be08dab01f40ac86d4a3df0c4c5ee427783de09dc0fa51eb863e302a8f4c5b504f1479618f8c06a3bf021409451cd834609e236bc5a10cae1b5a8e5c44f0c45194e78986db0b1e168432951c78a56138a8dac4811d993bee3208efaa357166c89351a98dfa0af28d3ced51d9946861bb837f181546662b3870ca32f196436d5195a32a0b1210bc217056d46561a88fa2a31b1c0415e517b862a0c7c5dd44c786ea4512133c267098d09de0218276a2df0c1c8b2c18704ad457e19e82a3043944560cb903f219a04fc16250fb8eea1df40fc914301c20444137818705cd426e1be8677103220b2842c501030513ce14d864f09e541d612d903ea04b37bc7d68e40a04315ec84c50078082375a77dc159056d382e08e90249c03167c89347798ef21e4a6f8c3750721379e0289084956f19742714737848e090c345c049213506b66f88db901c6382a043d0a90e6d011e043836b008e466a0b1d11505ad011e04386bf1dde021c1b59075026e058c1959247035a0e1c16983510d7e3bdc14a804721f61a2c55b82d48d17021c1b5868b23351e6e6f390211c011a2e043907502c606b409b836b0dbe1afc1c38ef70656491c169804706a20a5c14a90fb04ea09bc77790f88bbb17748ca42c1a00e3bec0644163810e06b40b182c105121e6c32d83270d151e6e04381ad06d6058c160919b06d6196c36f8289070e1e6c09b919285833f8c043836b035a058c07091430bb241d436f86170c2a09cc16082f30d1545762768166a1ab0d74111455f8abe10da85ec36b238e1b7a856c2d3009a0b4283ac667010d401e00b800d01913f8e3e080869efb492c7064f1d82e216b2751c36b1d45205620f849908dd1d367f18043059d1cae203872b1fb519569328bbb06362a6a0b7c65504f1021e0438327035a021c14982e1070205bc1b48e6b136626bc3a68fa31bda046c40a81371d9e0b4a3a6c0870526058c83a417b87020bcc803416f86d2021c19381ad070205bc0b1817b032e09fc3a687ff0e091d3619383810526065c18386830d1239ac3a682d11e3a05440b88fa109c647847778f158af636023a6c32707020a4c34a830682f706b4149832705c20e040b190ad1efa1d348f2817b05a6132c78a474d87020c9c85682931cd63b3c3488015129a226c3a68307011a020c635825c9efb06b41c0832705260b848568f7d002a253444d874d011a47a2856c01312923bdc44c808d0646020c635500784be05127bec1ad05260c9c170838102c639ac76791e502f60b4c78ac105026e20526d6c58318691bc60fc85b5218d021e378816f010e02140d691bd04fe30240b18b1d06ba2f7c18c8375071a1e3438d87890ec60cac6d68e1d18120dd41c687871daa31444168c1a9b5b313458e8c370b5e15f422180b51be6088475285f7026e056438285b5232e0b52043cc0902c62c741ae8bdf06320dd41c6878d0e7206b40438289189a0cac7018c371c3a26bc3828dbf1a7e07746d64e03888602d40784087835a09fc9138abf02c62c7461b80b5010e308a6d6c33f06d203848a1881700d6497c39bceef00511bc63788737010a2f0a39bc1ad02de1cdc13f832b1b5a0d7c1ba83930f121d8c76b86611c063c540b78737065606b41b486f11b5a19841c38f7d24b61b048998f5d1dee3bbc34285dd22d93df61af837507261e1c76a882d1ed3021460d4e0386be0da40b191d7213a466c0878b0f01560b542bd91648de306b40b7873704fe058c3788bbb15de461c5e68e031e2b38743824e039776058c0d6827f1c063c6c5f04e0397ba2bbc2bd835f06560de48d187870f123b5476b86610da61204375866b021e1adc0ef82d48de306b40b7873704fe0cac70187050de2387607091430bce3d446ded043251d1bc60b185af0fc60d7c8eb837507261e2476b909d23da2c3c2bd86f11b79380e6d6835f06ea) (ReplayFast.packedGroup 6 0x3b547d8909b1d1e15d435e8bdf163a07ec89c45758af6447213bc0a70136011c142836d04ee4774909835f23461e1c3c48ed51dae42748f6917d018e0fa42498499863e2cba249cecd09021b4c2b382b788d2107a13bc0a701360e543c383ed014e0e543c38ed5013649c405383950f0e3b541bc87891dae026c02385bf1d9a1ba4240827711f223f45d58b7d06be1b4c36885730ad238da13bc0a7072a1e1c76a85bf1d9a12043c6871b0f123b5c1ad82770ace1b4c2fb8449184509de053835b06f20e543c38ed50b7e1ba4766848107fa1e3438d87891dae1dcc142836d01361af413b81db056e48f489c86750cde05340fc8203049202ac8e88c370e7e117e38d8739136230dc221857501e217e4384808520b10ade3c3836d0d7a031c12481f922722f5213bc2131d4a09dc91e828d056e14f42fc84430892305213bc36d018e462421c864904ed0fb676a82fba3fe2f7204dd29501350bde1ad83928137026c05380472422484c1af91a30f0e3b5418f83ed165d026e0538329008e0e541de87870f121dcc76b809a84d30d7c369409b86f20ca476a82690cd60a1469e82fb05160bdc2b38235047239146fa845f01360d7c3698b2f236a2ea204dced506f21af41ad877d013610a43698481094a1bb45ae85bf1869117e9018b6e885300d41b6821307e645f405e81010e5e0ae43a784f71ed90bde194828506f209a417b8b2f17520fb61fe8ba085ef0ca4752866b05f60a2c109835b05ee0adc0ec81eb061611446df813f1d3e039c70642b78cd63a8435b84e70a2a190415c82b700721f3c3a487e10a8a17cc92942fb870634fc11b8307061237d40eb813f1ef90bde335836d0652031c13b81d903be40fc12442778cd6453435b42699d56480490e40a785f6029c1348bbb18160c440238b89051a48dc2148bfe84d315544a4894d008e0bdc13f826921a63f7c2c4859d033609da134c2f70bb20bdc13f85551292253431283ed06da09fc1c38f231dfa09a4936913c87db155413f83ed0c4910a61be86770232363a1f6c27f0aaa12f41f69227041a066c2d884c90a061a3c35b42f7a52a302c02382f7171245ec73742f78aaa0a040238b8918122eec146849322f62fdc22782f70b6a20645ff42f78c46165c2c58949129a0fa486b842f04ae1adc22f842917fe19dc69d42578a6a3dda053d29506520bec2aa8949129a011c053827f032e0e040fa81ef0086095c102926502da09bc2e680d524b5095e2aa832904fe065c0fa81ef0086061428392a0814f0bec0538c0904ae2fdc249836d065215544a4894d05ee16342cc91630d6e126414d8f3d033e07d40f7830b0a7f010c7b5449987060ca44a4894d0c9e14fa17bc38306521554312862b0c6a488417b84990d6d0bde1c1916302da0bdc90b463586a20a6c121816d0b9512661c192210ba2108431a849909c60d444154499865218d432e853e89272d3457e81fb0925095e1948555129225340238d95228e167c2c585970d6e483c271829b0931029e0538c0905f61554194828115fa2d340fd849317ee0d144a4894d04ae451c24c86b684af0bec1948bff18162d341408afd03f615542498bf7089e0d0c8d08047171218a42da82571b2212ac0fd86bd0d6e19ac72b425785f60a046058b4d15fa07ec194849317ee113c31485b5068a2ffc25583432342011c5c483630eda1d8c3778257043e0a9c09c8e1684af0bec1408afd169a07ec2498bf70b0215c412b46ef95fa2e248bb915e84af0bec1408c0b169a2bf40fd844f0c5216d45ff91a10aaa252c4a38047171217ac3b7927d0cd6095a053c2fb0aaa0ca4604828115fa2d340fd849317ee25244a680a70c06451c35b849906a60a6c873819f08be14ec21490d6893325344a4914707060ca4183819f0c9e439a249c04717120d8c05a91610ece1c745f6923708fb10f407840a787060bec5a6828115fa46840238b8906c60ca42aa8c0b0d7a113c31485b508fa029c69984991b221adc3358bff09561bbc4178831253e1c645f684931ac235b41e784749a6707ec74e8d331a6a0d5c145929b1d95029e2b180a688fb0bec1408c0b169a2bf40fd844f0c5216d41c191a1008e2e241b183290aaa1af423e84991b221adc3358bff0956395e377882f106220cc94f87190ee2124c12c91b108f136464a4894d1b2112661c18afd169a0a2c5ff84ab0eda1d8c8af80ab083a126424e91c488fb0bec1408afd0ae216045a691a1008e2e24194855518161af495286b70cd62ffc25582571cae16d4377882f1a7a4a7a12bcbff09560e0c5a6828115fa07ec194855505b6252c4a38047171217ac1458e570b6a1dbc3778305106220cc08887430e321dc4097847d04ae02147a652a585f60a044a4894d1cae183c6c8cd9107d218d42e5476f89560a441458329030e073412b876f0ee21d0c41986ef0cd619cc18487d702221f840968545054e390a3b6c82f0eda1bbc335916ea547113c20c52a18bb2189294fc1fb06c21c1a94ec59f23154a6e072823aa5330ca47d15297818604f217dc2fb252b0dc48cb520f8652153c0cf81f503de010c0c252058ec61c1c154821ea1373bfc2ae920e85f7011c5c482fb213609ec1028c0b01c20b14902509b98122e241b18c0718162d342df8dfb17ee2e24605909b240b2eec8bd828d24162ffa84dc36d180e)) (q (ReplayFast.packedGroup 6 0xd6c2df8dfb01062aba122c36d1bae401c06180431c2a09147208241056615847858e9284ef0db48be90070c3a36ca135c09b02ba301c8f28de9042a09ac1ca82150f161d0c3c38ed51356269c1b69179027a02fc8a18dff05f509ae6f4828724de36cc1c18dd6842b0db4061914884070dbc8cb415d8136011c1018379051208545d48a7f15c218e43c6873902ba2eac1b890d303fe3904023826b1cde1aac7448541172109ae02388fb11fe06fc0e081b31c063a247298b990a5a194a0aec379008e2b8431c87891dae1e1c76a835d14fe23f447c857b21321b4c367815d09023ce4376862d0b6e16ec8ce42158406026c94a821484332af40ad8b1a842b0d6c1bc83930f120a2435e804704d608546d88e06842b349410a8abf02b6390484c90250e4605f410c8e931c2a0aac38342159dae34942bd90990d9e0acc9028e15042a04dc6f7426b8512011c55e8b1b189a056c8eb8e41042f1c8c8438fad0c7e05f440a4203808e2e2404d804715360a246038afd02b642642b3857b1fbe30220ffc723210e1b6204dc1b1013507f61298e52831f2cbc5d4924f173103ee1ad82b8815b07f40568222814f0db4063917d07d202767d2841e8137011c04d8bad23d64a54053809b189e011c5d6835b1cba31441ca87870f121dcc76b909d187202748f98be1051a03ec692877d03f20a4458f81fb16e204561c390fa81f7011c04d8bad013a2f8414680a723e6314462783950f123b5c1ad909d18721dcc3c38e5d031e162c13d8b1f0af61b4c36784890c8a190c3be81f903fe093405383950f1a1c6c07d838701c2431c2da85f70892309207dc9b9136a395407d87d70eaa064402f81151c1a04fc715418f851a26e44da8b71050a084c1b680c722fa040415a82b909ee190c0c7877d0402080c2148df503ce07540f48d8d1bca37e4018818d21e21f3a0c7c36d22fa040415a80c7026a10a464b409d8136029c0238bad18a2313c1ca87891dae0d6c84e8c390f1a1c6c3b189b905b60ca41de809d049a162c13d8e55163e15ec3678ea50c8a190c07d818f09321d542ac81ff1e2216ac409850501620ec474c40fb8a32147c2fa409d865234fc3fc828481374a5410b809b014e011c04e80fb04f6349c13d820506da09dc86f838706ae484c26e835f23461e2476b914301c2427407c826f04ea47b414f80c722fa205c135804d048103ee1bc8fb107261e1c76a831f01f50276053821701360de435e8047013a0e546938d250f0e1e243b98ed7070e0fb41b6820506ae0a2c2688bab16fa0d7c87d44d1840a0e1c1ad829121f648f21f6c3ed06f20e543c38ed51cde0e1c3c48d250d7a011c7d880fb249616345ef43ed808e2ea45ee835b1be21e1c76a91fe85230db4063917d048204040ac82b4813b029c0238217072a1e1c76a809d01f72df44168ba0813b026c053821707da162c023827b1f620e543c687390f123b5c3c38ed5049a0de435e809d0b5e48f414680fb1d4a396c6bf81e703b607a4268877d1baa3924763803100b613b484087550eae1f543a487330fbe1f3c2a481fd042a112406980ec81f736b49248b1c813b029c023809b04f63ec410b83ed0522079c0f483950f0e3b5493d83950f123b5c3c38ed50b1a0a343ba8ed5049a0de435e914301c2044487080fb18b231f46bb8cad0efa016c840809d0eae1ccc06940fb87d203848a18379093e1e4c07d857b05d21b4c94784811fb116361c38ed706f21af4577857b01c21b4c36784810912481437886ec8523162c72a804704f63ec41ca87871daa49ec1ca878d0e361e2476b87871daa09ec14886d30d9e12043208f390cd61adc29e81eb0bf636fc07380e11c190a461ca87870eea0de42bd87930521162e13d826104be07540ec81d71d4e38347508dbf0be2038c2f68e9f1bea19a475243ed872a0fb43c34217a52a085a2c4c35b06ba2b822bac2992531085e04d8329014e011c10b8bab06be468c3c38ed5174212ac79c85750cd6445210bc0a701360ca418f8047042e39bc1ca827b0f0e1e247d88ed51dae16245d58ae10af6416c2ba4589872a1e2476b87871daa39bc13d81971caa0b6c1bc8575090212ac62182910da515d61c0819706f23ce4376866b0b6a433483a813f04f10a461268ed509a2063c3ab87331a7a1af42b985690af622f407084991c1a0a4402f80d3013a1df210bc1971caa0b6c1bc86bd008e2ea4626835b07221e1c3c48ed509a209340c787551dae1dcc4d4814b1a7a39bc13d8b1b042e3d9c3228643240a07fc24c42178b0215c410b87d689a3147c29186e88933052c809818e842f0a4432182170ef9124e18f8b7c81374a5404d445f84720a1213bd1ef1751026e053809b008e09dc22f91dd24260d7c8d187870f123b5c84e91ed07d2126476a835f0aea0db4063849322f9117e053809b072a1e1c76a9271008e029c04d8277072a1e1c3c48ed707da1e2c3a1878d0e363b541bc85bf1d9a3a44374848109a215d422f8bab06be42742c48b9888bf0e543c38ed51d9a12041bc85bf0dd20ff43c587430f1a1c6c3c48ed70d7a0d6c2c4923d227219d4337814d03f2080c22f85670da649042fb445f86da3a3c12380ab23a2117a2c4c36d1d22349c8be80c707d23bbc0808def093e16242b385a521f21b4c2fb8e5317be03a4942458988ca107a2bac5bf1d22) (ReplayFast.packedGroup 6 0x145c28c8cfa9c2f354c6a283cd18e5384e27584e91a950246036804303a20242706c43f0af234ca703c4eb07963ea21e1c5190a91019603284730785380e15887109bf30b1c7d64df58a323dfa6f7c3771bd30e4c19982589bcb16fc7aa4ddf86ca15ec6994dd7806613c47f7468b85921a2a6eac0411ed51cf639e81b9036636726e9c233205d36fe11991be9b7714947c54db786f212ac864863a9b6b01b47f6476f89521dbc79c421984322ea26d8d043078e0c126d7c15b064238ea520c40104362b7251ccdaf147210ec5204daf888e110460b4dad888a112c51a473b86b615ec39d4dab851a482a6d4c35f0af63afc31c4d958bee1c6c3e642fd85fa1e3a37ac3890de936467a984b49b1f1c0c8954d8d8b1e42c2331c5a10cc61b7a3c1c6bd03f61e0c76644359e9610d26bfc37f0be91e4e3c983d907a639c23ffc3270ffd35b6195920c85f70dbc17d40398072445a6b0c5df248534f61b090229a67128c8864c9786d247dc91282d6960b0df459b476d89521db42584ab786f20ddc1ba8b44936b0d9436849ab82a640f24d3c46705a520be7ed89ea9057127421948198a72138a3e7cdb5079636da3c9ce75079a39ea104cfcb21650676271820903391e462548f568ef336bc6d483cb1b551dbe6e988348edb3a343e3476789523ce23b0c34b06860b423a7c4a906f20d747ab473f89520de47ab472f896a1c7620583948de3007c00880c88ddf0e9c1d0866108dd1ba61bf8f548d9f0de47aa4675893a10ba334c4a309422aca32ac3692335042622d81088c9f02140974649a522344c6348d172236344231dc35f234518d628385b08c6713f428082d08c3b0de41de45f5895244da2e6c369244a0b4c168815123ed16960a8815303e5042614a81088b2f1314879459389461284521458d88822fa22c5c4011609158e1af83908ab3010c845451f8d820a4c83440ff827e03fa27bc35d06be230a26ec4a324b1134625184a117f512ee2238c1889330da477b91cf06ad124e771839487bb167c2279188877b0d7c8c2925885fb1ebc25a42b986ba0d7c4f94277810a111c1ee426ba4360e5200bc0172365092e3278ab6845708ac7f9409b8136051211bc763043d08ae8d38760835f13ec77f416d8ace46220b5c329032e40fc16241398a0e061204dc27706ad00d61959246804b026c01a8fe3004a0af415c40f782d612ea012c0351fc6026c15e8f5d004a447c1258e531c5203dc73780fd8d4244ca07bc2dd09262eea012c09b07160af407b836d1fc600d48998f5d0a5e1b0413b922106ae08140d78eef004a05b42a984d103e103de01a809b226603dc07e81391c52385409186a11cdd03f604d82bd1eba03dc88f826722660e2c3608fe306ae09ac07e842b093d089e1c586c106e23bdc31940f7827e00d404d82bd01ee04ec92884d11b6503de04d80f707163f8c89982771eba1b041ab85631e36084207bc017003e03da01ac09b07163d7489986c1006a0a1c144820504c60db41ab81451fc609da07bc2bd023d00d604d91330d42026c24c827b057a498c7f1836d006a03dc0f98553013644cc34086c107163bdc77786f881ef44cc34082bd0d820e2c77b816d044e0d5c26e86f8806b026c27b911f093209ec15e926322661a041c58fe30d820db477b8633042606c47ae852f03ba07ac213842d085608dc28f9213242200d42ac822b06ae0ef413582fd01ee110c0918e1a8ab346247ca82fc806b38c47128e2f1bbe38b401a8e1e8a3f39547508e451d363a7c28c84ed079e41742a44035806a0f3c84887ce846f08dc24f80fd04d513de04d849904f60af493191330d020e2c7f186c106da3bdc7ae852f04ee0d5c910822709ee07cc2a983011f1e009c08f44f781360af4268d1ad1f750bf68bd8b9884ef0bf413b4499a322026a012c68106023e3c012811e88533e5c70643ed86ea1de21decef706ae092426e85a50b250bee2d186570db10a4615782ad1c2509de07c826b8c760a7a122c15b153507fe3c8882c831f3b8c410415d86da45f204dc18f06da465c0c7836d008e05745d6809b1582302c18e835b189e31441ca87890f163b5c3a18083213a30e48be8101025204448a1818f02ba011c04d8ac101060a1c15c8db3070609aa0c7c15d01362b040238bad163e056c144818f06e207fc720418f975a2b0458f815b189e4084628415d808e091404d8a7f11f6057413b86bf22560dbc7ef85670b22168c5c48323072a1e3438d818f040a0e1c94982fb06ad09de02382451752026c53f815d17562e241bc835f0726020c3c48ed7213a2e64148828704ee0e0c15c42fb870e450c0708eef01f2138c71e91cd053d0916122820302b90bbe0de8e5285730cb432a8e6e84d70db46eb9007252d0916135809b02ba011c12282b905de36ec8de837906b60e4c3c48ed724a90bbe1c3820506da450c177832d0caa34fc6df83571bae401c07c80431c3218dc17d42ef81c2450c1c3820506da0ef463e835705de0be46df827924260c842da83631bf62aba1ded143070e0db48038fdd02790bee72282b31d510ae604d861d02ba091404d804705230db48be8387040a450c07083e9200e03d463e83571dee029c777849f0c7a169414f8e3d05f209e2122c26b013605740238287048a0e0c1968655077909161438277048a36cc6dd91bd1c9e))) (q (q (ReplayFast.packedGroup 6 0x58c31f82350a551f9e0e8853d03ea14341d086c5093a0d2435f86c106a605443f3825708d2119c0b1863f0502269e38286b68fcf139c0d881dd03a214f40fa85351c36144467d87591c5a356a3accfc51fd514d62f58b390a6a11a40938cbc8a6b386c298853508d2049c66245358bda11a4295c1271985077602c81d1036231ac67b81dd1a52386c3f38d2b0a5614c40fa8d311a6e1d6470d85311a6e14ac69885351c3614c469b852b1a6214444d383db1a5a442c48e8d348fcf07746948e1b0fce153c69847e783ba34a470d81d118d633dc02d81b10a7a0f4c0fa87e71fd2269a64fc02d01d2022a4d3d1031a6a2ce430b8d3e8fcf14442f58b391a6a3fa47e841dd99ee077469587e71a620744635805b03623f3a3f3c1df1a1d077636286c302a20e8c0ee8d310a02471a0eeccf700b2074463590431a76148c1d181b10a7a0f640fa81dd0a6234dc29a8f5f0eb317ac2f68b391a6914d63ef87d5218a327a0eec4eb0a46074463580330732016c0a581b10d8a1b0c360815109c6141c2858d351a7232bc31687e10fbe1f5c78887d50ab63d940c88d371a5a093430785e880b307440d886c3069e1b041a9830503ba077c02c8c6b19ee34c466785190eb234ec29a89a71a52415c3f38e2b1a551f9e28c805b0fbe1f547b887e71f4d269e0e88c6b03be34c429a805b0d8a12740a883a10a1a095c6958fe91c3614bc69b815107421b1424e850d04ae34ac02881d118d6077c69885350362269c2338d38934f146427490270a8e34b42f690f51a6914d61ec83d31a5234ac29a8e1a8eb3074402c8c6b19ee333c0ee81df1a6206c41a4835305b21f543ef875919a20f646948469134e18fa668d0f71a7219940908cb88eb307740ef80591a6233dc0d88ccf05b21f543ef851903a231ac11a87591a6a0f6c82a4caf89d60f642a4475983ba077c02c8d3119ee06c466782d90faa1f7c3aa8f110a3207446358235046634d46448caf0eb20f4c6958823123a34da3acc4e719ee333c16c87d50fbe19ac28c87590a8e208c2f68d36995f00b427390e88fb710041d6405983ba077c02c87db1c4a077402c87db19a633446578b390a2a1f6c0d88feb0faa1f7c48e8e2e99bf10946534caf8fb606c42f58cdf09720f6c1ec8caf1a8618846a74caf824a32ba724ccfd19f2442c6804cdf8fbe1f547f58cd099a701640ee87db0362337c6698e459a0618346844cd399be334c02d881d07b6049466d860f19a9337e6698b3919be139c717c12519b1337e28a85450fbe1f5471783db1fd6337c6814e2f99a2016c40d4cd399a6334266fc3d907a6208c67d4cd38bd62ce428a805b1f221f543ef812519b633647e885f307b20f4c4118cd296731b1435f8cde904714c470d8e2e8fb7077c0e881b118e6319463088231c8a38dc63b853118de2ce43ed4e4583620b643ea87df0a3207442a284eb09d231b42338c789c6f1b1435f85eb0bda31d466fc2351f41208e0d882d90faa1f7c28c81d10d8a1b0c0a88e1b18da13ac7f38e070a8a0f546378c710746138c2838c750bda1f762118c7680b307740ef8353069e0c140e881b10d861b0402c87dd1c5631ea3eeccd10fba14d441147dd80b60e8c36286c30d82054470d84e309ca1f74712868f2012337a712c12519ad1f7636186c10fba1a3c6ba47dd8d861b041ec868f1a9901660ee81df06a60d3c18281d103621f7470d80591c2e3894718c3d307b23502712c1d1167231ba02cc0591c4a38c46398c6518da0b748294e31824a389636186c10d1e337a3eec1d10fba3194668c12519951f760e887dd0a5e31ec411c12519bd1f7628881d100b207740ef8353069e0c140d8853b0fba0b746308cd719a60f4c7f48822995f049c2348cae979311a46604b3983a231cc63083cb024631b42348c5e8fbb06c4288901d0faa1f7c26281df03a21b1435f8e2d10461f7413d827f0b5604946398c7718ea247627390ec8fbb06c4288901d0faa1f7c0ef81d110461f742f5891d024a31cc70383cf0a8a31b463884e700a243d463a491d83a206c425c812518e5208e6308cd707a64144671869119b91f7641187dd024a31da3eec6c1123a1f745e4491d8b7e1f745e2482396721f7634d8d7707a631f20eec1d103ea153c0ee453f9a9e0f3463e41dd82a20d4c1a7830503a207d428081dd0d8a1b0c70d84e307461aa4357853f104638946ae891d079a33446948d4b08e61f7248ecc6b18c20b7c239891c9c4b31ec6ad83cd1a99208e6328cfb079a33e23acccf7199e34ac3ed8d3a8a7f0d4c1a783050d8224644b489790cee34ec68382dd19bd077636186c10a521a3a0e8c1dd03a21a6c69341e588d632ea0e8c53f03ca208c0f081dd03a2389470c8e311c6e344c1e58cd119f234a483082dd08e61d6409187b5197619fc235862d1a9538de6ad83cb1a9938c6021834906a614341dc846708d20b4c0ae81849c5f108c6a14e2d8d3635720f2c1e503ba345a712c06f2119208e0ee81e51a2e38940f081dd03a206c44114e2b8a6a1a3a64fc13f193d208e3ea834f06a633d46879061199a38ac1838d231f22017c4118c9c9c571f546879061199a3dc47c690431a2538960ee81d103ca06c43ca87df1a2e33d428c90511a3e119c68884eb1fde11ac01d8cb49c3f17c468985311a39386e36286c302a20e8428684e29c33) (ReplayFast.packedGroup 6 0x1f7c3ea90c50eb5171648e84c19a8e2ce468843bf80be0efc25fce130d4a353a1dfc0591bce1984390419180be1ccc02c8c7318da379c0c884e90cc231e20c8c05f18da386c2988c770ea20fcc02c8de7054240bc109873318e6171425f84c1032231c42f8846718f2192c40487ed0b0e0efa0c8c5c50982017c6368e1b0a6231dc0a8850d03a2319428880591bce0a84817873318e60d541a4910b0096064412387ef0fd638dc40587e10a8a06ec3258c6b059231e22e2c15100be31b428681d118ca386c2988c7707461b1424e825718f6052c70d851100b2379c150846718f218b432588050e12156c1dfcc7521fa31a20c8ce1b0a6231dc3a883f300b240bc109850d0e6631cc1aa83492216012c1238c751c6e3fda02fc1510d861b141d187e709c614c4288849d04ae07441df83d507b213ac1cc881d18e2319463d8c77084a3174129805f18d2052c71b8b3918ea156c2e287f30fee1f5c3ae862d032231e40dd86ad18d52f263108c7c903b01647df47e7877e0f541ec80590eae3efc63847578a16141c2758399069e0d4c212875700aa01e403d806f18c2319463a8c7918ba14642118c770ab6094c3f38c7b0d420c140b147e7829618b417284c3032b1d740ca4757898a3d2a1dfc0590e660efc7df8c728e670544280881c877f0f5c1d480591abe1f9c1df873319ae1a846ba900519fe0b941aa834f084610946b88279194a094c0448a6e8e671a8402c834f06a60c3c8a190ae877f1a846ba86ad1ae618b427a83990752016403c9011077e3d6c288842519fe35c4652814b00b6094c5e482db032a1d543ab87d70e66156c6b791091922038c81a4bc989363cec23747e780fa01641aa834f06a634c43f38e2d00f240446ba8f5b0a72382c2128d7119fe09e465281b905be094c53741638d861b04715405980b20f1c0b14819884a32a23f3ce251a611d6e2128ca08c7f35cc6a28d75198218b470141cd874603d40148355093a035c82f416382c601640e68d12878300cc7b241d18d8a1b0c1d1881882c701640e681d102c631a20edc56f00061f5a0e9ce191ae9058e0b18059039a074c68b416380b207340d886c50d86145c1e98163074214347c28caf1fa212e42f581db03cb1b1435f8d19222634520edc5f11a39058e02c81cf0362058c88d8d2882c701740d88fcf02c6352c09381e482c706c41e9851700ba3f3202cc05903b6058c67a41df87963f220b1c1d100b2076c63481630782077c1e9805b1f8d077e1e087d50fbe058c28c805903b606c4356863f1c361f9c3ad832b03bd1f9e2748d1e8eb734541ed8e1f0a8d18fe02c86ad07821d54788816303b6384c3f38d108783058c02c81db07820f6c1ec832b1a2234540efc63f00a20d541a481de8e43139c2748d7b2216359a1e0c1b100b2076c0b183c10d4f146468884eb0a9213ac79846659e0a0f0a1e0c16300b2076c0d886c5093a05441d0850d0782199412b8d2321ee347c3538d268ccb0f04689901508ce347a1e0ce1b00b61f7c7b883c11a3a14c480c8d128783431464e87df1ee214341d0851900b64074362849d02a204fc66682d90232348c1e082571a25077e39090f5048d07763598d7682c701640f181db1a2d01661a7835300b207740b18cd103be386418386651aa6334c07a82e88ccb06c40ee816303be33fc66880591c3235d47f5875b0e4a016c1dd86651a8a00cc5e48127198204fc65280e3134f04dc648466583be058c66881dd03a207d467f8e191aea06c47f5875b07761c9402d8e1b0a7638bc3328233192200b45e480e901c6357c2138ca48ccb1afc3608127198219944d34e2f8502183435b866519a538b68218e169c331a6c6bb4d379e22375a5e4c1d10362022c70b81271791334e0938cc083bf153c0a88501103a077c66886c50d86386c2718d13069e1b041a98cd3079a1a7c1838d2312f2246433b896899a71abc6a74cd182c607446398cc58d5e31f240ec6c50d860e8c8e3416383ba01640e8853d03ea058c40e8c6518da331402f813f18b9331e02482331f3133160e88cc518de14640d886c30d82331c3ef87d51f22407463d82db1c55331e0e88cc518de01e427585190362151471b8f5b18ed3316275851903a206c403383cb103631ec662905118f21a4463e4cc58796019c7f4481d82c6074429e81f50362207402e8fcf07a6145c6578cc7097132be1e9805d1fd120760b181d10a7a07d40ee8059036232bc67c8d4100b614646628feb0faa1f7c40e83db1a86108c6a4891d1a8e2ce630c8b38903b146440e8cc79fa217ac59c8d46998b35048218d4c995f074429e81f5036213ac1ec880f1e221f8425c8549078617ac2898e191672340c68084230be633f2407c4eb0fcf0f647f241638fce058c1e9805d0362203c65784671a0932be70d85111f99203e0b187e703ba119c70d8511036211a41e9880f024e331a407d05d20a1058e3f381d10a7a07d40ee8c6508ce019c70d81d103620d241a98c7909d211a462f8163056218fc1408caf18f63e44316880e995f1afc360866b0a5e31dc71b8baf17162ec46db8ba28fcf386c28683a103a214f40fa81dd0d8a12741a7835302a21f9c6328c6f04ae14c41838c7b18ee0b7c71b81d106920d4c2348c5f08ce31e40b182b10c7e0a045bf47e78fce07740e8853d03ea0d241a9846908ce)) (q (ReplayFast.packedGroup 6 0x34ea1d5c059038a06ec1d5809518c90eae104869518f5082602c83be83bb002469c8549012307140dd8c79012234120edc0050d421acc6c3414d8f423c440ef4067893611ba002c067000a05343598d4e835700242a1414d829a06442f581ab00b200ac35685210736126c0ed853b08dd076e275800900b21314283840d03b631e46bd8d051fca3c1488141db89d618b42a187e11e22201c4078fef0756191c0ed8c74829b06442f581ab00b200ac35685210736126c6b98c7309ea18b40ee879508de14ec2628507081a35bc67f814b0e12156c0a68d7083bb13d40048fe483570774004852100b213ac2a187e10fbe3c447b887d9101e0254630414d8c1635da033c067000a064468b8621032235da033c1ab000a06440a684eb0bd61484004820900ce07142a187df1ee21f6430f8bc92521082669f86211a1d05362f58521001201647af87df1ee21f640a68ccf005642cc635414d80120164360814d1559002e09981350015053600485210bd63d7c3ef8f710fb213ac033861f029a42cc63e414d8a4217ac0048f5f0fc23c443ef8f710fb213ac033863f0dc6187c21c839b0c2a08240a6461f80b200ac30f414d80123d7c3f084eb00b21ae435f86c118aa31d40a68c7905da3eac62f42098a4217ac1048f5e8c7f016431f860b19b600ac4078c768c7f360c3078d268357353c00286211a2105362ad862d0fae05340a788a5112e227c37281aa800b03d4002461f877e332a0dcc30703723dba033c0671035171667f866b069e0d4c698830703720b7c547452b8d8a1b0413081a8898331d459c8c68830713ac27384c08057010c7e04005800a06446bb8d831a9e349c0c18d810012016436286c1005613142f4824d04c234243d381bd012a31f2015c4eb001201640158ffd1932100488787951e223dc43f087d91f52338c29585c5224a34222e2c1bd242914ae36286c3002a010c7c28c7d037a3422015c059005600dc0c082331931060e59c8d26800b060c07a80050bda349c59c8d80800b064400284c5030603d4290866b001201642958e130d6e150c3f08f110a76077e6c28d4f03be332229dc04d217514ae1dd8191000a13140c180f50cd616d429d85210012016436286bf05da1ab46a78cc909d600ec2a187e10fbe3c447b883ad0fb20fcc67185a900ee36042008c992002448488d8c7c8a3b34d40e28c74877f010c82341838322147207ac6c10d7e1c12002c1910d8a1b0c0a8800509c63e3c07a81830d4a35da0c1c52107360024360818309ce0efa0c1c6ad00b20bb40c883bb0306192430f8b390a5634d20c1c015012503d602c81510d861b14271801503063e3c290819107760e6c00486c10a3a384c1df85c501ea024c30fcc751672192207ac6c100120e6c2908e13077e0a84163800901e9171636080090736148470983bf0542171416380f581ea2ce465a8d1123fa347a2e2c3bb032201f43248b3901e914d66b78b391a2d147635f86c10a1900160c886bf0d82141c00280f50bda14363828d7681eb1afc36087051b0100160c8850709ca148400480051ade150c3ef8f710fb2147466c813f194d00162ad850b09961394290866b032210e41cd800900b21ae435f8151000a315c6b9862d0a1a1b8c3728d770d6634c431f804d01ea1e843eb814d029e26f44d281ab8d921b2c87f84ac81eb19ac1a783530fb2147466b8ca500e203d408f901703560c1a286c62d0d82271456287d7102235dc33e86b3063634c2002c55b0a420e6c36085430fbe00143848c1d0cda30a2002c5210a861f7c7b8800520310efe2f6855b1076272c4cd866d20810ebe0dc8fea84e3353c7f08d8483230ebc1df819100b2140411f807d00120d541a786c10a1a3d3c138853525121ac46934535955a2aa42df8a708a1b186c69343bf80b2140411f8d1d0323187c0c88450875f0164662855907760164280928d047f149c1d7419180a2016424e8b391b7e107a028c059093a106c8848418801301440048059009a42141a9873105da3e6a028c00900b2126c0288de71fa501461a483530cc2441a004c051005a002402c8e17017740bc6f3917f0ea10146004802d00be01443a8405f9c6231bc1e58c6c80a30024016805900be31bc1e5805118d9017e004805907b20f4c6a08051a05e45fc6f3404b9ef631c41e98d50805b016404a4009801220740c8400980be1ccc02c80511a8a1d4402590fd005a35bc00484ef08ce35ca025c7331a2d00b602c849d21fa374c20e400980a21ccc02f8d450a1a012c648802d1c3614c46b8910b1ade156c02c902f02a2074467f814b07461b1424e82571aea1d441f985111bce0a8410984671ae618b43258085100a2024384872d001202ea028c05f07b60efc0f28541038a06f439083a300b21b1424e815100a240bc2868de71c361d4410981d104ae0a8429883f319ea392467b8d071a061c9c7fb8d050fde18b480641e580b20d241a981510b8a40bc2868de71c361d4410981d10a2214c41f9823f03ca11a423382d30d66360a0f2ce1b0a2214341dd80590eb6151448e85eb03ca43f429a8d810d6634d23adc75107e6016481782130fc21f7c3f587d5218a1d6c3aec55b0bda161a3adc0590eb6358c87e8d148eb7442c66f423f9c92340c2ad85ed047e24722e2cd430b8a1c861e38cf88b8b14642118d490b8a) (q (ReplayFast.packedGroup 6 0x19c0be82c71a5a06ec67e903903b6359204cc1d31a2902461098191000201840a68d5f09d600246b180911aca156c2f68099191e100478683aa813301840008098812301840008091017b323c04cc2331a29024603080011ac6084c0c8814d1abe13ac00283bb001201641aa849d069202ac01b84010756091c3cc81db0e5a33f40de81bb18e234b40488ca3013202f204bc4eb0012016424e850b1a2a074c7fe8d63191e10041d587990fda0824109875d1aca076c67e81bd0376025a104c50b00b206040bf80431a5a0714638409798e2025c696414d80020eec33a806100020eec0a686051ad505363628527093a1b042f4843104c63452030c00107761b1424e86c1046a0184293814d0bd2077e0708430829b18243028d2680c3064402c81df07f20fec0308d6f22123242030c517046a06440ef83f907f60824002800100a20eec0048059093a074c30681db1ade324c68082331ffa331c0dd8fad0a16329c69a82c7029a0182104c00100a20eec24e81dd1ade324c29b864683bf08d40c8800100a2082430f8d1703ba35bc27880090a5633fc0ef8cc70ab2324230fc209000201440048c17046a082428b852b000201440ee8005077612742f98d01037a06ec63a8d35012210c228bc0010c5608d2104c2350002014402c85170c3e44240e98c910c7e082463f461f846a187c3068d17046a187c3068647800218ae1dd849d0862082602c80d119ea001402c81bd0411187e28b8235000a000402883bb00b2127431581db0c3e18fc3238cc7190606f40dd8c5b01223222323c059193631fc0de83bf18b918fe1dd849d2209187e1dd849d192214de02482331f3210c228bc5eb046a064400083bb0012016424e853703b6145c6b78cff09e215663cb83aa8a2f064400485168a6f06442f58235001217fc6bb85178a2e41e2104c55918d1077636286bf24f10646000805107761b1435f81911a8a140410481dd1a8d08260c88d450002350c1dd86c5093a1b0410485eb0bde352468884d78a4e12fe2f482630861082610482358776000433a42098ace06446a285010002350c02880590d8a0d54361834902a2149c271801503020824645824707fe18244c5420980b206446a285011ffa34420efc3bb093a10c20c8c0011a86014400485170322328403087a50fca34440e990631a8d074e36286bf0a0e08d42d841919a22001402c81911a5207142ac8c6c8323001400083bb00b2024463681bd19f2034433a409180861fd2002c005032232ec0488137191501860309018812300140488d4500b2064465d804d0002350c02883bb1a22135c6a383ff0be62ac46a7860d0ce90646000800500a21b1435f81d31a8e141c2d481910bfe353a0e9c101000200146a180510012016436286c30d7e1b040a885670122351428b84e70be6151c3ef888f15562a8c554858307fe298c64582330c4e077c29b8f851a9a074c67c41df893643aa0edc0d10861074e7b887d50736052c7d38dbb0ce219dc3848ac70ade2ad2048c001001201640a8850107761b14361888f09c6149c33a4005800201440048059012212fc0e9809109e2001401d8001001201640ed8fef0d5a1e546968f71024e31c40218fc10d3e33543ec8d6883b7040403341d3800a040424d90eb012213c4002803b000201441cd800900b21b1436186bf0d8205440e981db1abe0fe4559889511222ad41d68ab10ad2138c3ca85ef0a221f546b887091f0a14bc67f8d750cde3e9a0edc1d301220004028805903b60fe42f98ab083b702442788001001201640ed8ffd191e0eac78887e11c0d076e0008d1483a7001400485eb03a6024400080510012016425f8d5e81230014000805100121b1435f80911ac6141c2d485eb03be357c0e9c5171f5502460028101000201440048059093611bc551849d077610bc0a886c300b20024285888f154e172c7e140078d4a3602002c00100a2002402c8209000a0fec551400584120164048800100a2002425f805903b6002400291091922145c00381d2800b35bc28b800483b7013430f850100b2076c8848ffd1a31187e0048059097f0fe4551420980b202440008051001208246b18d150c3e12fc647461f88022a8a25fc00100a2002402c86bf04662aac551858314c50efe1198fae875700dc3ed420980b2013426b8d1483bf18446b541dd8b5217f433a41db80b2324c26b8c8483a73f3c6484191877619d2048c001197e014424d846f0a161aa466086c50d7e145c0488c811f7217ac2f985a91985024602c8ffd196900160038fce800302440ed80050872002402c86bf0d8200040c8869b1a7607140dd8c7b0412341a0c8caab155a2a9c25184a9095a1f1c76a8f391529000604881db032234fc00081bb224208246844001812200040ed8d4f09d2145c32080050012016435f86c106a615245558aad154e1f843ef84a31afe17d47888f7114e20df40ef83ab1512013463e82e1011d0246002819103a500ae307852a800300140c880011ae61a546ba4001800213ac25f400183b601640ee87e10fbe3c443ea8f71000234e46a58091075631e40158cdd0fa20efc68243ab8a2e42ca000cf71000a002402c81510a160eac0008d4d0a6f3dc436286c3111e138c29b8f8d19f100060048fef000240620eec51703b600240ee85490757076c00283ab0d2a) (ReplayFast.packedGroup 6 0xb600280011a8200cc001843900a2002436286c302a2140401b8d5509e20fe41d687990fda00b410980671aae149c4b284e280cf17bc7fb402d8002350400180371aaa0fe40028033001213c41d687950faa14041cc80590d8a1b0c0a8826d2126005427185290a5a00b46ad8cfb1ab20ebc1648d2a806f00043998003087201440ee86111ab9001600080050e66344c00280010e6631bc0c982131a821404001843900a2002402c86c5093a1b040a881d31ffa355464684f107f20eac3cc87ed006e17ac2f784d71aad00de36286c31fee355c29386091316138a002c00100b200146378043011a000c21c849d22210016001843900a2001440e8c7503a631a2002c0591f7e0012015cedf000f097c4154005800a000c21c8051001201646398c7718da139c1fc8007209e418a003cc730a3214546328c7b00f63b7c7cf9291154500160018009103a31cc636851318d2001462d8f291e221f848314005800616d421c8051198e20aa001c00100060014003802b1aa62074639402b80b214043998c6f047e019c6ab4007800a000c00080071aa600ac3588d5c805b144429385290a5a355c6ad8cfb0ab618b40a587088057000400480590056155c689402b9a560d3c1a985290a5a356c0dc8cfa800f001c0018733000a35dc31080f4800f1ccc68b80058002001c0028d4110463522002c00700060014015881d0fb900ae000802d18dd00160038003000200dc6ab800509ce00040048d5d1a2600ac67d805b0d6634ac40d869b1ab500de0038003000a002421180370bd603d46c14037878e340c01b910280c306f402d8df4800f000c00284e70a7a002402c855b0a26024404c800700c234446348d0f25220e6405e8125199a1b04556888b20862a943eb866d1a45018600180050132001c2f685130122018405e8f1109ce002404b81c51bae079204bc00509ce002402c834906a634a41d58097191102f628985ed0ab6139c00480590fc21fcc2a39103038a05e467b4061800a139c004906f18da0014273800900b23c441d58c5b0eae3ff2003c0990122144c00285ed0ab6139c0048059017a1f843ef8f110faa1fc403086ad02f6001c6368c7907563f2462d814d18bd05ee02c81799ff642ba003c6ad1e220014273800900b2001c8628cf91a0a0eac7e48c83196605361198df8800f0014356800900b22064003814b037a3c44289855b0c82053434e8270829b139c0a6862d111a1f5a0a6c425195501860048c6900c233d40de86a6817b001427381aa8133024428980050bda139c00080091a82344c637809920da002402c83ab191a08cc3458fad1ab20b1c7e48cbc8133144c2f684e7001201641a483531a5607147af87e11e220eac6468097846608c47d64091903a019e02185b500b212748458436806f34dc3f04007884a326a002c001000a355459c8d12800b1ccc29a8423001201641a78353000a2ce40c18d471af20e6401b80071af6019c00786a11b62058a033c6c1155a222c28990f70c5a1f7c3848d810b6e188455440079672001a01bcb3900b23efc63a851d037a3404857817b2009001602c8355069e00dc002805919ea06f47df84c0806f344401b84eb001234742898548806f002402c87e11e2234648848c85006e443c1f981dd0c2a349a030c05906aa0d3c002cf2b215d000e02880030132358a001c0611a8600046a887331abe13ac00480031aca02f481c4003800634b40008d510e66357c0308d4309d6002436286c10a62060400285eb0bd234541198261191e33f433283aa800b01840a886c30d8a00046a883a30a62138c0bc87331abe000c696818100ce359c6a1800900b212e43f087df1e223f2465f80050a32145467e8d6900f60c0c66a81251fda31c2002cd671a863c447e48cbf000a34b46af8d671a8613ac1cc86bf1ad218b4048900519fa052c40d82df0e123c1c2b78a9081230d3c1a98307061201ec0e64003800235443998d5f00ce359c6a1800900b2024467e900500f60bd46b480031aca3b7c68a40038a2a18b427583990ab640e43f08f110fae000c7f74091800235440338d6700c2350c04881790e66357c275800900b2025c05ec7e11e220eac05e4097878606f47de8c7081231ccc6af8519029613ac1cc83a300120164362849d0d86054412b853b09c635a465f85310c5a3f247698d6480cf00046a887331abe0e8c00480590d8a12740a8850b03a2095c3568d6919fa0d3c1a98d2d060e06ec7b740619a8600046a887331abe13ac028800900b20d2435f835302a2019c64780971ac610041d58f110fc201846b3850b05da08240bf872303a22acc532874d19fa15ec8818c7080c3350c27583ab1e221f842008399012234b481c8d65029a01840c0c1c503763454638854d19f9053635f8c18812f1b1435f863481231acc6b540679a86002402c80491f5a0604150850b1ace019c1638cbf0e2218b46b4869d1ad5019e0008d510e66357c02c80490302142c6b391091ac6350c275839900a2002435f8067155601866b580610d3635a2030d0f70c5a14543ef806114ca21f42b7870880c315c42c188910e11001634d8d6a800300040288061000a323c68a83bb093a14da033c0591a5a071463883bf1a2900160008051000a0644030814d1abe0eec04b80990122358c275800900b212741d58f110fc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c25080f51279022e1b88703232d008e045802309520f0425940f58116008c2da84a906f23644376408b8b6a008c04580f500f621842ec884706fe12843b6408b804612a4045807b01ea16d41d183a50882176446a837f0dda20cc41b87710e3e10c40658de91279008e07a91bb12c603d404591bb00f6264c01186050c1a46ec4bc83a3074210ec73e8e73079639e2011c0f5237601ec4c98023088221ea032c3230e39008e0458e8307fe03d48dd807b1326128425987d30e3e1f2476b808b004e007400a83a10046180c1ca8ec300ca0c440c0827d050208cc45489ab011a1cf21ffc0f52376129c4d1408b81ea46ec1d183a10c0e183c04583ff12f101960328fdf13a10f0607a85b50f8e3b541e0408b80f603d43058601081610e42da86cf0115102e7ef820887870df47aa407b80f603d41d283a1078610642ff86031d050ffe02880048787113c07a43af9b8e0ebc6e6407b874a0e8421c841908720e841d280f500f6159c2cf841b015646ec1e183bf13a223142ec88e312b60de491443bf89460efc36943c388720e841d280f50ace167c20d80ab2376207c4128ed50eca0f0c464896321a2489c47343c381ea16d425483c18dda0de41bf85d911a10efe1af836511690ebe1e58dd0875b0e941d0841e83bf0ddc1c940f583a6136426985e901ea077a1d5cd9509690e9e000824281eb03d4777431d8af217da07ac02b0b6a1afc38280f50639017e02f8e16863b064421c897512f2128c7aa837912690c0e1d283a1018e106a0efc3a3074a077a17ac35f21390b561af848485930ca486642c7894e1212138cf5d0d36467a136c26d10de111c4b8426d8896111442d4263947210fc6d6425f87a6370a12bc6af0d3e44ca11fc4af0f5a1f3211ac40b072108c608786ee8413128c250898e83cb434c30b86de83b71674871402b83b600ac38192950055064e1b7859d0db100ae43581e51136020c4a6802b063a26cc1af81db032608241c6878b0e8604c20f2c02b136625341af81db03ca0a042aa8209063e0e343c5874303260e8c1d081310f2625ba104c37706f223742eb89ba81330e941d0859f0131079645f81e5129a26cc0ed827f10d6237479f81fb136625341af81db074a0e843c4876322c2261410480ab083e186420d420983f6076c1d283a121aa159c95141e5929a0a8400a84cb030a076c18f81e50d66349c77741e5917e064c26c84cb074a0e84708813720fa16c420d86151cdd07762b3841e83b721ac01281d303221c120e9c6c11ddd07362ce9152832704041d083a7005611bc4a6831f039a0e8c00e801507421ab44b7808f0325073600a801d011e07320e8c3191be5073608083a3074a0e841d3846f12de1aa470b849e838b0dc409e41b986d60b4a0d5c293070a3b9a0c9c7cf07a60f6474b41918d7e3bba0c1d12d1c45060675a84011bed05fe1af91e282f70cac0b482d482f30dfc3b640bd817a3bba0a6c3790be902f61d08d4f09ea000467983a31aba1b0400e8015074e11bc05e80f5210625e44b488f31e220abc3f08d3f1b561ad448c8d7706523ea40e1809318f903d61d18d5d0742007400a808f0a7d02f60008cf306920d4c15082d10d6a0cac7f68d7718fa070c84b40bb874a0e9c6c2849e8133031c20f4097870a1ffa048c4410965022e2ec8f5506fe234203dc3a50742433a032c9931fb62322030c52100c9016630a86210485015e1ec8dc880a3007400a808e806f1f2425a4033851a49d2016c48b096500ae435804711fd001e1ed84eb00660eb47c080068013131426785ac800f015c07383db011500163c9877880070d942bd84a30da5000600080590175000602c80030872000401690af00f600ac00087331a2e0544000802d03a2139402c9005000e1ccc002807d000600242f98d1107823c443f084b925220bd469185150a8500b60168d110006001c004800500021ccc0168d170be60f0478887e1220633d2016c00700021ccc0028003001200b46a2803309e20fe41d687990f6600dc35f86c1089a17ac286403780021ccc00280030872014407380e9194a331c648402d800e0014001843900a2002402c86c50d8217cc273802d19f206f488180610fbe09343ea803707fe322c7fe8cc7098a32848628d490bd218346a74037800610e4028800900b22a8a016c003000e17cc002800907823c443f09103005a071467b90630a2a1a84683402d8012001400380030be60f0478887e122060fe421c805100b22ac47af85131c89001e000873307460014001843900a2002436286c302a200b401b8d471ade00cc1fd8c93000e35e429884e30a1635ec0488d010a3206f402d8d19198e329c073808b0e4a1f948284091806e00040038d7900b201ec76f8d18800f00dc68c8037000600040488d0100b242bc2da8439000d024601b8003005a351c1fd8c9300021ccc6b78005006610e40288009037a1e8c6538cc71a3100de01680030872014402c910903a600dc1fd8c84806f000c21c805103a63442016c0010e660014001843900a2002402c8aa3005a074c6b781bd1a0242bc29c807b1dbe097c21a402d80021ccc00281511a2e34640de850703a233d2000c00308720144000802d1aaa074c689402d800235040168d53000610e400280510012016424e83f907822a8c78881bd0fc233ec0ed90391aad) (ReplayFast.packedGroup 6 0xf4c0008cf3005e13b46578fa8805f00bc0008cf30386058a003c00119e6001c04c8d77036e0f1c6844007805e0644003802f01d200e46b583db18fa01bc022809303ce349a01cc02f000e02dc66480390e921f843a587ed00e2361c2118d8303aa104c0798c9883ab14540008cf309da1b1435f8545123a17ac8328d8081e7000467984ed07e610446c0821b0eb900e60008cf300721ab46c240e9800e01c46c3800119e6119c2348d85199243dc79a8038816f11a4003c0711b0e00bc24d8d4f03ae02ec63e80070d6a35dc0748ce32022108c29c84251b06342465680b7193204dc356846e81d30484664800119e613e42358d8521063c1487b40079a4e35ac05d8c7d03ae353c0388d8718b21b1435c86bf0d8203a464c800715562ab40ea8aa307ee0fe41fa8d810472165c2d885af214e298c80885030c0635dc7ed8ce31b0a360c413862d21ee1b8c24b87df01e611c422b41d59ad6075c05d8c7d01d23264003800119e6353c27c803d00e2361c362849d0d7e0fcc20c90b90472429c7888d770fc2145485190f70bd645a46c24007817631f40eb800119e6353c27c803d00e2361c01781d503d234246bb852303b20fcc00390a3195a17c42168d8283b301c46c3802f03aa342429181e91aee075c6a786bf03b20fe46c082390b2e40447f38ce283b3000467984f9007a1afc7848c192146084c2f5857b0b5e3602074cd6b1a9e127405580e907f6106c51a40bb817600ba0ebcd4f005e02646bb83d902c731f405dcfd71a4d026635a802e80e31a84017c071005e34fc04c8c7d024a049c6718f3b199101c603880bb1aba14e404c8c7d1a7e04948088ce28177005403881530d8a1b0c05d8d770a5a138c0b181d91a4d02ee0008cf309da026463e83d31a7e06fc0188fa9024e1f846648749216e11ac6c2407185b634fc0008cf3013231f40df8031069e0d4c6848307060a410c05d402f9a7e0004679809918fa06fc018834f06a600bc16d807103ae34241828079017735747d387550e9242dc6c28693017645746bb41d7869e47c20b1cd3f000233cc04c8c7d037e0d241a984fd09fe18cc6c2853f055e29e2038c34f06a60c1c03b8308805f34fc04c8c7d005e01dc0f5402f83ae361c01781631ab900be684852503ae361c69f800119e6026463e81bf00621b0c36086951b0a42dc3a387d5005e427c6718071195a1a3c129852f1b05075e68480551a7e0004679809918fa06fc01882df1f221d543a490b71b0a082403c8d5d03ae3d32104cd3f013231f40f5c12519c5075e233853e8133026469340bb800233cc15782ad1b0a11ac6644099817602540f58d77205a342404c8d3f000233cc1a78353200633247b087470faa41846718f6b002201146a783cb1aba0c34183811e817702540f58d77205a342405d80991a7e0004679806f00d6357467183cb0fa2353c3aa87491ec211a466440bb9a7e00046798355093a0d241a981b1017644a40d98cc9059e3424156904b00da184c64c90371b02092420f8a411a9d026669f800119e6075c0d8912903663424825806d0c2640dc04c41d79a7e0004679834906a6082468481d71faa010466482cf2169082669f8187046235dc0f582088463000467984ed1a7e08c46648f371ec108c669f804120063dac0378ce320923572104c1d30d3e361a0e9c34f06a619ac1838f6e817706c40008cf303a634fc0df81b30175074e0d8800119e6025463e81c303231ad46bb40bb98fa36d468440999a9e36040008cf306aa12741a48c990492107c10d858a80b3112c7ab405186a20d1c167402b8b5e141420d402782b60882011c3790c71005600a802a803b112c3974015802a008c1d183a5097100567778099004e254c0c8895b09821f2476b83a30742000400a8059017635746a780510d521ab463e8d772252446a00ac4a30746007400a83a5074222d41df8fdb136a159c49e8641083202ec30d808f00be24d202cceef06aa000401183a3074a0db402c842e804f074c0c8895b09821f3439c87c71daa258c25485eb1bbe3b3438288b511a208144b1885900461384013801d002a2514416891524ca0234444808301de03c463e80cb0156021a04cc09903a613043e9871f072a0c7c118890c81330de404c820910ea128c1af913f0fa61c7c1c8831f04622132104c08b10de1afc1bc84a904da12d43e387d31daa1c7c7668ed1072a18e44238853063e210c774884c81330de404c82090c720c0c3c787af096a111c4ba808b04d908260c883031189026604c81910606238c1d6878f0f5e44fc25a843b04110eb601183951da20c8c495926511450c0e1bc84a909460b5204cc3790952133c04c83030eda12142df835b03b62412181c4a106de12a438685670b3a169c136914f131502661bc84a90996128c10483030132031c1d684391386159c70744cf8322132c8bf820889970de425483a3003a00541d0913f0eda12143e985bf06be1c7c4e183950646228c04789750aaa0a0400244c180460e8c1d284b5097310e4217444d889612d20eec0c703b910ee21c8302886b12a4766440b88960ffe1bf8de483fb38240fe8e90812312a404843c1a1b212ba03dceeb00f606cc6c943a786fe1e0a119c7bd0005060638b86d281eb0d541d340bd879e0f6c6e040bb817a02ea03dce4b036e3992011c02b00f6)) (q (ReplayFast.packedGroup 6 0x1bf4113408797ba09b425a406b803e0dc409e86bf177a24941ca8311063e0c8c5bf8a8f0216041432d820f1d4605945f283790c722bc42c881691c46168c8f38761052e021c0a2803900ee01ac2a781f285bb199c8e98ea285b3111c25a401f803e28840558bdd096a1f3439c80f1010a2f1200fca2104da2f7200cc01f00320052167c35f1d7e0e4a156c37717ca47545a041eb8cc61afc807845907d210cc2d982ad03d6118c36f422586e2043411242ad87d210cc2d981eb083109b62238bc484c30de417b40d9840a02fc06c90a884974704078423d8bc2176c01c422f845e08f41ab4241804a219a118c13b1ded06ae19383830d0e025c0d586fb0a663d448fc420986de4a4c17d8f130b2200e20f5c55d0a6200e200ac0150b99079e00a8c96833b00540ce41d9802a12620ebc01523ed075600a824a83a700546ff41c3802a49ca0e0c0150ca506fe00a8ece8377005471e41b7802a17720d3c01522d9066e00a85ca8323005437c4181802a448a0b2c01523e9058e00a901681e7005483940e9802a1722049c015249901ce00a868c80e30054180406f802a3cf202fc0150ba5017600a916280ab0054873404b802a3c7a022c0151f2500e600a84e280530054014402f864e3d02007c51509d21512003c0070d36017c022807100ba00bc29e80070002003c0f78039012a31a41ed8d14807301c4000802f00ba14f4003804500be003c0f78039012a31941e9842519f500e60038071000200bc02e853d008a017c00781ef06a60d3c1838095009600e463583d3084a34aa025c071000200bc02e853d03de02540228c7b07a610946ad4039800214f40f7816305be1a94037400f8d7e1b04074853d0692003c01c8cfd00ea0f6c0258c64801f1a94049816300021afc36085190e0a17ac30b85450fc21f7c3a487d500aa003c6788d6902ca0f6c64a908f18f501560b182d900aa04fc66740558d821afc38285eb0a32024c000835306920b440b1853d0eb23e4402a804b03e603cc63c82af18c5017e038805d005e058c29e800700020d3c1a9869b0d4a0c1c02f81ef19ea343c000835306920b440398a77063e2a1a039c2df1a4501be000835306920b440378a7680bf127435f86c101d21c143068432808b00bc02e853d00e200041a4834f00be01cc0f9814500d63754022407380e201740178163154e1b04038805d005e058c55686bf15560d3c1a984a3095212c43e38ed500e619ac1838a89105a2a92039c6c100e201740178163155a12a435f8aab094612c43e38ed500be0d541a78d7f0dce47a4538405f80e2017401781630a7a000435f86c100be07cc5558aad154e0c0c54a4069894612a40c0405f80d20d24025d003008b3ffc09e402f80be04fc025805d0a7a01c4000804503ee00bc02f91f90a660f1c946405f8096017429e8071000201140fb802f000e0f1c362849d069e1b041a9819100e610dc218860b0351012e00386bf078e127436080e90e0a18342174045800e1a94036849b008900be0178261000e0f1c35f86c10e0a188433a402f83360f1c0d380950b6a001c0008353069201c435282d100ba14f435f86c1252206dc53c8a83150a29fc0258f7b00be12a425184b10c1600bc7aa87c91502297476b87c2836f1a9403741a786aa0d3c7904045a006023c022846e8337005436186c502a6066c271805d0a7a01c400081f70332001c352849b036e14140d341b780ba14f4038800103ee001c352900b0a1d069e801846e832341dc18481a682c700040c8816319d5064600081c1037633920b1c1c1036e33da093c12702c62b742bc8ae282c7160c2bd8b9a824f2e74572857d175d03ce63d800118c631ac1a7835318ca0c1c0d990ee80df00046878ce9055e347a031c00100c633ac67782b11961018e7bc82af056632e202ec05d0d5e001a02ecd17002a000467680711a62001c36283550d860d3c360835300c631cc0df803100ba07cc67f805b01e601bc0938d75060e0b7c7c8888515261d543a490b71ae6058c27185311ae206446af86210b8a16fc537842504f106461eb84671a89058e35f8a91000233b401884e50a12140c7b68d451ade0f5c2bd8d5f0c422a3a093cd3120863892079c00700e2018c02e8cff000207cc6988ced18e606fc1a7835303a635d4079904319ae0c147c140f380e234c4003806300ba33fc0008ced18e606fc0f981d31aea1b0435f80e90d8a127436086750c1a14bc25f405d878e34c463980f300b901be35f86c101d201ba079c46919a634c202ecc731aa601746a2805f024e33044d3800119da06fc35f86c101e603a46af40f39fe23e0464f406380e2018c816800119da34c467f81b31ed6004402080451982351485087470faa488c698800119da33fc0d9834f06a60b6c1838fa72086354a031c00119da01c4698800706920d4c66b80f305420b44167846d008235147ea84f9007a33fc0d9806302ce1d1c3ea8f910d2235d2079c00119da01c469880f3055e0ab46b9846b198103ce038902d19ae34c41a786bf0d820d4c1828cff05ba2e0c5c08b7906062df2074c6210e0902ee7ba838e816f4a7c3c4409980623db2049c00109da13a467740718d66001a037c04b1abe31cc1e88d52807333fc67d83cf19f900be00083550692090420b80f4800f001c04c8d76800f001c6ae80bb18fa) (ReplayFast.packedGroup 6 0x1e1c3b58ed504620324142828302a6055c0658143027e095412c85b500c61af43b3866b061e07a449382e305ca33843be41e989460b3c39f8567087215543114063850a48cc1bb8283033221dc4e68063094642fc0f482cf1322159c8e5423183320a1414184f7135e236427588bb1e7e07ec3c38231028604fc1fd91bb136d0fee76a84bf07f6248225fc15302ae0ca41824231889e13b486b89b70b6a180c25f90311242001c1c1823081930a143068013004213c406490d7027613fe0a180071ded13c60cc82850c2e449c27582850e02188430b819909e213dc27f8871139a449c281c98d0942110439f44ff83320a1430b862109e213dc380846b07261e2476b84ff107e3f6c893885c89ff128c0cc82850c2e188427884f70e0211ac1c987891dae449c27f84411fb61cfc46344ff850a1c04181899089e321544ab88b1119a42fc818893889db175486b4063a30e46ec009801b004211ac4c889b709460ef416786410ace00544849127027604dc0318ef689d7136c26a84cd09be219c4d788d923c242fc4c044e58896377a271c3670a3d0c060aa815106da09220e6c4a3059d066605b830110aa0e0c1c5884f10ee0c641ca87871daa0734045886c81bf066406f827289c3036c06a802903a615d226cc55504fe135e0fa804303dd0bfe17f82f906ad116622c900e89a7160c39544cf84fa3bd2008c3710dbd0036008800d023d124e1b284930da50f562548379064645621d8c1d3228506fe19381be845f0004117403b80760ec202bc3d500ad132e18a8daa88c7144c48e43498d0e118a0d7c5fd035d0066008801881eb0d2407a44c3800233ca260c3612409052e0a58f44866b0cd48b744bf8d7a44e2160c017058106fe1c081be89730ddc914419d833606721f6c35b07d9125e1ad925c877f0d9490c4093864e024a074c70101d10bb61b88ef30b4e031c0ae82ed22cd0e8e37e91968357128c4f084a3153e128c33483bf1586112c24b8ac707461f4c38f83951da20c7c54881ab1505125e1bc845f14d645fc54182fd05ed117e1bc82fd0c710efe2518a9f094646ec563866906f20efc1c9863906b629ac8bf8a82877f1e3c3d783a3896a128c2238aaa86e7081494e4235846a12c21a1c6bf24fd07962f682ce839b02dc1c38845086a219a07dc313051a03ea0a0c36f039902de35f81e506de3bdc0f2836f02aa054425c81410492169c05b83a283fb12a48a740b786e60e1c1c184b9016d05061c383830282050c1b984b903fa02de1df849703ca02dc1a188cc83fb0efc26d84d50bd23f7c869845f0f820c340fe86971cdd07f60a98e531c523a540fe82e5119512e60ed81e4892f24841df89b7008e23ec4a4835b06260e343c38ed507f720b44ca43bf83ca0dbc21241e583ca004c01080c91ec60c041c380130042079406483e9060204ec26d84d5003610940a185e91e9610da0f2d29503ca0efc4a48497060202dc1fd449786e210921dfc301077e07940a9801b02a20e1c1c1814307160a140f881c5016e3fb4465888106320b34358879a877f07941808373070e0e2c1df88d883cb46ac0f243fb870e23320f2c3fb06020e1c142865906e20792243c3710e190fee009801b03e202340f8815302a20c041b9838b0286319c21c848707f60b346fe80e31b3e36640d9879b0d621aac86944879132221c43f8893114e0d74250879088e302346cb446b86f20ddc47243bf89b6135426684df1292476c4db804711f60d6c1c987871daa0ff44ca40b786020dcc26d84d5049a17a41df8487016e271c2548471028611aa238c301070611c44924487929e257c236c44b1bc90efe1b884810e1a159c1df894f0896453c4af43bf86020dc41c18659077e0c342508489090e0dcc05b8395124a261c48087891de60a3494f88c0816f0dc422584970902121c24484a1016e46648a740b786020e0c1bb892d08da2644484865906b60a347798393016e231a24bc44b06020e0c1bb8de5125a125c24cc4a7133d11b61c381530026006c0a8865b0ec20cac3588287011a0b3445343438e0a0e0c1c3834311be236447288cb108a11b42548497889611c6259846f8fa61c7c768446d894249ac469446b88723fe4220844b130d11a632286430985119e2bd8375059d0b7e19282de8847108c45d88ad116e23046f8844505f9118e0a98157070a49f222bc11108ed10ee25184b0877f055c0a891b683e30efc0a980130036054435a81f0884b1b041c58ef6883704ec1ab430d861a106a211c8b1063222b220dc8e9063e244220bc3650af6111469944138dda17bc2594411882226fc2be898c8823160c2bd898687f7054c0a88de31b1206d46f043f9935e15ec45d43f78b5209221fac82510521d9438f90d5066e0e3a1edc8c11fb6261a1e7c31307290efe0a980130036054493043ad800e403a1d2c677006507c604781f08747136c26691971fbe0dbc2d643a1870e23821a7c8290e3e0bda186c315063223ba0e6c27d03990c0635f83711ded0b7e0cb8f40855b0f040774297808e28da106c275212a058a043c5a7231501ae1068d8c803f28845de8bdd00d62f8c00f8bcf230e1104578808706f20ab2043cbdd052e2ef200fcbdd00d62f8c2518bbd003e021c1678567206210e414bcf5917ad021e1bc837717ca38745a0406b80d61e3c3d7808684db))) (q (q (ReplayFast.packedGroup 6 0xd6c18f82f71dc21e1c2df87b70602236a172c4ab06fa19dc08c82e5062a0a3475c43b18d5a1acc36d43a1864e06e211fc23f08090d2e02388688693199c77943138cd60c3608c83ec8603159423b42e5873e0e6c33b847e85c7242c8ba892e859b1c7c31d429781060c84098416b832e0ca41c0816b20ea09e2121c6411dae1372084c33f021109060238a5082130424049423d9d46199c8c940bb86f21af40fd835d017508c610283450532090c2678049004108261048eb7079a3af2104c3d907a63ac20f8c4bb186d01ae1f483710cc6089435f849f08b204ec035845b005201ec40b928f078a00820f5c3e901c2450c24f8459102e116c09d81a705d24a3a0dcc293037107a6102827d00ba48ac39b4091894a02420f3c08d08663bb488f85e1202107662c78028836b09ec162403d8ca200a200dc03d0035059e0da816683af128404841d588120f8c21b41d3852e2e420e1c34b1df107063c787af0f0e3b541bc84a90946104c0e641bfa50e0042031c57900c506ee2ae855e836f3e240b341b389d2192a009c01309c1069e00983b0833b004c0f5419b802608f20ccc0130411064600981e68303004c0ce41658026075a0b1c01303a9055e00981d282ab004c0e14153802607020a8c013037d04ee00981ba826f004c0db41238026069a074c0130335032600981908127004c0c0408d8026059203dc01302c501ce00980e880e3004c049406f802601ca032c01300e1017e009806e80bb004c02f405580260172025c01300a900e6009804a8053004c01c4021802600a200dc70b09f21e72009c07b00ca06c4064815102a60084009801b011a1ac4166407b8042054c032815100f61abc064c065036200840a98013003605442384065804207c403240b786fe3b72032c83d110e02dc453842500ca22640d588a106da0da409d887f1106461c18f8893072a1e2476b82690006159c893889c816f0194443889906062282032c0b71079018e25282ce8043018c01085d902a605541c392828043018c12681990246008409b827b1142055c382806507420322032c1530026006c03240c9819204da0abc0210332018c09181370d820e24064413792ae093427b83a102ae2734070813682af054c0aa84a906f20e4c3c380e11daa3f6413c413782a605541c4879e8043008442a894f024604dc010815700c60e1c0cc81370042054c009801b0e0a221c0d98ef700cb130c0328d0883670db4144415780c609ec458895f0952139209bc0210246018c4a78855026e09ec45884e5094e250209bc06323aa0a22010c35f0246128c031819902a6004c00d8387026e1c14010827b019202342618d0918fa06d441e88a703d22272010c705070e136c266801302aa006c01085ab036618ec0ab89c7118e3c540ec41b386be128c3c48ed704d206cc2bd883f118e07a6225873e83671e2476b87871daa0d7c25183db138e12a41bc873f0dda10e42da80e11ff1055e1ca863b063e242209bc063070e048c0cc801302aa006c01086c103b203248c78136828f0d7c251844b0af63b6a09bc30d072a1e2476b84a304d20d7c2118e1d0821048e12084d503321c1436084cd09be018c1c48867008e23ec4a484db23b6004c00d80c923c20a241fc834912420c4c263878d0e3625ac22485f70bf616d429e808f25021692032c1b3036a055a031c147026e01940cc8063122224b449388cb124a3cfc3c389211daa10d2031c19900ca051c26d84d50bd21c14120812300c607a447089cd137e16fc18c8ea683d30c0c235835f094621dc4e3849900b1018e0a3806503321c14120812308d6018c18883950f0e1e2476a8ed704620d7c87285670606271c84e81e91321048e032814712be048c4a78855119a0dfc251846c846323844e68435137d07a60638300828f018c1b68424826f018c1c18007019101968dd806481930db477b406580c60664032895f10ee273423581471322267c4db84411eb101960cc80630502054c009815500360544032885512ae2334443837f06da051c49c84a512920234220809101063d543e6873901e203bc055825323f63692032c19900c60a040648137114226bc0a3898d09420194048413780c611ac09b8147818e167c18041378c761e2476b87871daa0d7c0648063050217ac1098147026e234c4c088931072128c3b384dd07aa0b3c28d862d09de17047818ff6826f0a0431d878f0f5e1e3439c84a5059e159c18080ab0122226404180f1087a25aa064c19910e20c0c433406380c62524031812301922332091c19912ad032603188550192128c031828511620d9485f8939024604dc0a19233224e257c2b38068826f449c30190d6824704dc09d842512be0dfc09190d70b6a3d5422389308247004c00d8143027e3bdc6718cc90242048c0abcc7d206634fa064c063050a22c43068621217e24e4278813b09fe3fe2031c063046203241428283033213dc470912f08d623941c984a903d21e1c2da8e8c80c708c406482850506066427b837707261e1c76a8063118644bc46384a91fb207a2031c19909ee0ddc1c9878d0f521e2476b823101920a14141806302ae0b8c2518fdb059e159c89788771322113c83585b307520eec13b897685c744bc4e6415786ee0e4c3c38ed509521bb42da81e910e2435c281406383f6066427b83770726) (ReplayFast.packedGroup 6 0x11d625486cf096616d43e98f230e3e45c455c447186f211b631c846b86021e3a233c4a9073e0ffc250835b06ba30c45d2917f162d00f6601803d2376312a1fdc37703f6456c8a2403d807a2da41fd92270b0a30c458b814389421d3a01ec03d02862c5a01ec37909520db41ee8c31088212840eb8f570f8e1f4c1ad8ed50e3e2e9479c8ed1072a19ac5ec831106460e0c149921f1e822ae47119221033e00f20a1c37909521af41ae863903f61e1c3c4878f1daa1dac3d78f390dda075c33585b51862435c0658143027e09540c38109174a10cc244870705160a341878bd888670de42548484884b4824774811e884730145a5840b1801104e0ac850e8823112c2208c2e880b0d8c70644038806112c58a414f81c63b541bf81fb0efa1bb4375821d029e18c42e182a92339100e58c8acf07fe2c521fdc441244e30c21ccc70107310fe62da8eda87b3017c11840c98dee1a04064416d87b209b40b6419d854e06720b6ca4707b2292c8dd816d07f228020b6ca49149605b41ec8a2b090247548c789ed08ce28721fcc16d14560f648dd8a4909020ddc79f8da9039a1e3c4f685670af21ebc51e9189087212d21ecc16d149a12a4523416d82da291a1e9c2ff04f10e7e1bc84b71d9905b60b6839f07a627b41ec8a2b14920de491c8a3d094210fc3678de50b6a28041c38205228603841a1827905f20e6e07c839a87a705b41e983d984da29321e9ca2b073e29240b683790c721e1c3c78ed50f5e10d48a58a0100d628f21cfc08b02db0e7c5268a4b094628ac1af91bb1492383451e8e1d14020ddc1ce8da9039a10e40b689ec879b0d7c251873e873f292c1818a2a873b0ddc7ab439b80ee047a1cccfb50baa1a04379805f0302154431142ed8b363a8a043c20505da09ec04341c1838218ea1a7c7750ed60dd40c492688697116c174433b8416055a19cc5a30dbd0b961d983b503360a9c0498dbd233d0b8e2558ee0857b0d3c134423f81820314010422789fa13ec00841218af6124a05bc1fb016d038e0718121044e08fc25484a307320e6c43184b10f9a1ea413b8966847f038c4ce8227024208fc4be82bd1ec6266215ec371047e25f433182250d7e12a415e87c71daa3b340f588d6857b1134431423f86e212a41cc839d0942022c11f899884b30fc401c423f887e12b43e487ab2332100a113c0e3132d063e0cf8028824b0dd411a412181c604840928943133a218c4cb818f237626620c7c44d0f921f4c76b871f00063cfc45c91d511ad04c60c78fda824b038c4d04121a52a1bf44d040378f5600da071c0e3044e046408884a7047e048442b812512b2128c1cc839b09621f343d482771265049649d83710cc6089435f870d01160e8c2b3895112c2112c0fe82e48243044408c823f04b2128c08c82bd024221cc4949175120e0c7c00e89c107320e6c38082e28243046408886bf06e21c3404586fd0242214442f8383044a0492090c6bf02220ce411285a70242007400f8383024b0a9c0a24121824a0c7c098844b096a1f343e987390e3e03c409080ab0caa22aa19cc91b131245d400e831f11ed0a9e153900e857b4a5415e43018f5e113215ec30110e6241c494839907360af4171c9cf06f20bdc3c687a905c509662538258860345d43e0892884b30e641cd84b104b21f343d4830104ee21448ba884a86030c048ba891686030964478423f894e128411f80ab0caa0ce412c88eb0706212c25082590156195405a830111550ce6055891310ae0e0c05a88b3060308541b6813d020e024a11fc4a1047e215c4289175109609661ad831f073e0e7411a833906761ca211fc399073a1284220823e844f038c1cd839f094e11dc38c87cb0962128c12c895907360e7c25384770e321f2c25a84b10946089c1b886bf094e0e6c1cf84770e321f2c25884a1106224ec4b082250cc60c040458950860310d4172c1eb119d089e4ac82270dfe215c225895084b3038c1cd839f094e11dc38c87cb0962128c3dd87a907320964136887305c709dc4b942a788b6023212cc0e3094e0e6c1cf84770e321f2c25884a310621efc38f8259139e0de441682f7125245d4483425981c6129c1cd839f08ee1c643e584b1094212d441887bf0e3e0a9c0458258854f0dc4225812110f20de417b839506221c3442082dd0b4e23da12cc9c906f220b417b8131803e45d448141218c720e547688379063e0b8a071c2e5137221a418087010716252c1a588fd063e21a41ca878b0e861e1c3b587b7079a0f6c247848d09021e3439c87890f561dcc3b1839f073626a41ec88bd0262048423d812f0cd6467c7a885b511b60ddc0fd929f04b20a9c15580e31a7904860888121223e450c06588db01d60ddc0558da9038a26c2098c86907a604c21edc101021a0f6a1ecc21507b204041edc107025a044404943d986da0e641ce815d027a260c055844308090f562158ff501190f36360839f073611dc23a81110cd6447c8cf80cb0b6a3d4421588db093e0ddc22d8259011a07ec10a88bc860344bc01242e5860226c4255839f07360d2c4a5886911fa0de417282f712461e1c3c683831daa1edc39c8f3908ee19ac08881452286032c06b80dd11b600e41e6813d015603ac1e9c08512d90f361a2836d061e22f40c390c2878b1c140124301811626a4255839f0736252c1bc834b11fa)) (q (ReplayFast.packedGroup 6 0xdce361845881c7038c234400b81c6002a0a5c0e302950d560718712869b038c3c042bf81c61f5a154c0e30efd09d6071870884a3038c38741e5840e055a0e6c45d201d0246042847c806f0214726402d82da00b401b8bff188602449138585185a461c589409197fe011c5d0831f18860d7c62083c5072a1e2476b909d1c3a30b201bc02d188605b45b2803717fe0d7c1bb804717420c7c1c6878901222c4c8c381fb185a113c01e85670293449c83580c5000e0ecc2078459054e03a4838403d9dae1aec134803d1ee502465ff804717420c7c1af8377071a1e2c3a1878d0e721e2476b877307ba30b425286d30ace024421e8c1a81230db423f8f6906da011c5d080f1015604f40808129022205141a6838304922f540ac8800806f310c5ff835f06ee011c5d0831f071a1e2c3a187891dae31041e2909d071630b40338b1302ba041c01b406786be0ddc1c687890d7636a42bd81fb0e7600f624484c0806f057410a81010126477c60d402d807a05b40168091006e1104223814900cd06de13e83728293489c609406782da019c22391bb039a07943c387890f1a1d8c76b873916aa038c25182690ace449c05585810ae2137476a835f0d760ddc0fd821d0292307c25486ed0dd616d42e1862d029e435c3bf8133026a032c3da90c301d606dc33f41e59e7e18ec5b541cd82da111c2208c12836f02040a54067888e46ec03383dd160d019e071844109462d6c619897b06ee3cfc254861d039a1e1c2778ed50dda1bac2e185c100ce18b4781403782da128c01b91870e9e06dc91385d9227630ca0dbc4a30e9e461c1af86bb23762dac61983771e7e07ec1de8f57039a1e1c3c4878d091e159c2c087630e721df4893862f01564374078821d01020aa40db4037806e0d7c25185850e7e175c58c4037a3760d7c251873f006e2daa0e4c383028a0afc0ab849d06aa0722048c16d0122027622584471839024601e802d013a05b4251874f028e31248c38c2f1c3a02420a3c0030602209a048c16d09461d3c04884a31b52051c1bb83750b6a09445b540a786460c7c53e409d805a05b401e809d03ca09d40538b1503822c62053c35f0946029a1a9c319003909d68ea8e1d16190796070838706be128c0f2835306be42740e086dd10522c642da871f1e460e541918aba83cb0d7c8ea918f162a2bb476c837503ca1b7204ec35f02da128c13a809d0806029e1a980a703820a545d340a7838245fc619409d8d82029c5b38b15185e0ddc063815d07d207342b3809c814f0efc0b680a7052a2b7a053c0a7165a0a5618f801c814f1b042518377077a07342b385730ad2029c0718f3f0f1a1ce41b686c10dc225ec5cb821508fe190c88f8111057e2f2c1f68295092d0efe1df8b1522fe30ba1dfc3bf159e45fc5ad43bf82da0b3e2358f3e84eb0d7c2518275059e0d4e39f8c48859f128c2bc81c1059e0bf61bb8b6a84eb09d40484295831a19ea13ac35f094615e476d82cf0b6a0ddc1ba8251a33e1a1c59e409196ce00de17e8f3e805b05b401e84a3006e0244913858517ea2bec2208fdb0b0602d441288270f5a1ebc01684088123128c600844b01222bec27280030af6122c86d88251c3a1eb48338bf48123300422591d521b602445c383631c1a34cc5fa820d8ace031c0ae83e9056d02468ea8c0521b60364225914301c20e1c048917f17e9024625184b30f923b5c102836d0af23834366832f0c823d542da827900ee10940b2835300020b5a01bc03d02da128c5a580911802108c2258037170e0d8c1068afb050a000c2bd88251db61d9438d85b5077e17ec8cf928102b2056c29e86850d0e3c9454c420d806e2e1c0b6803d0946024421186c116960db410687f917e908361b18c010896427436e881f104a16d43ba8739233e11fc3358687223e2ee4088807986f600ca01bcb4b0122300401e803703f6000c41287650f0a204a01bc16d007a128c0488c0108962bec8bf8bf50af201e42458655015600dc2044079807a0244600816d0896128c211838b15f645fc5fa857909661f243e687ab1dae1c6c36685f70c8216d494080190caa02ac05f80c308120084046809307c601e421b4091a3762d2c01e816d21b630141bf809106ca42fc5fa820d088e2faa106c4a309663d543e487cd0b6a3b5c39c90d70da6032c2b3917701d902460718c0506fe436c49f84a30d762bec1b683dd17ea024422087c70f921f343e58f551daa1dcc76b87390e8617042e186eb041a2e1c1b186d30da215fc32184690efe1c543da867f062a0a3412880ab016604f408082b5052e3db2128c0e301da03c406680cf04a202043be81330e2508366028afb07ba2fd404884410f9a1ce4106808517d508363c280f081ff09f4102836d070e45546ed854b00ba09d4106810524120a5424d80fe83a3031c2e7403d82da300c01e8c4708ce312c23a91d50bce38748a1918f162e4a0461885af17b20b042be80b503a111d60b68c03007a311c2338c4b16d20ddc23a846b08f511fe06580dd01ae03b401c91c2857f055c15f83f187e2072223dc38b1da20e5417b8bd906220c8c5d284e30d0e422455c8293040e37b40ab447598062da41bb816d007a311c2368b1688cf112c254846716d20e1c070914308e22c5c10280d908ea1284618815d22fe00e45d2807706b60c7c13c85b51dc1) (q (ReplayFast.packedGroup 6 0x3f6c56b40a9808a02a2114c36d04510b2e18b834e847b0dac11e429f85960a7a004d231001111ee363802c874b0df41d24137a26204da0dac20503690b7e1c082de807713d401d43f586ba0fd21d2c11907490dbe1b7859d0dbd11c61bb8375167511b61bb8379141111ae251835f0469093e127870688d315e41344467a33244d222fc6611d910bc660682f1160111765df8fdb15d10e261c48b61140e2b540ea874f16e646ec5bb43418f8a3f6c2c1848b068110be5fd8a31160210bc5f8445998220ffc606442189a20f642108a2f217e30321cdc39b07b210841b0842307fe28bc5f7842f816a0242211c1fb181e0694519439b87362e3a210cbfd07fe2fe2208cbbd07fe2f02201c35d23c50fc60bf801e87db0ddc31c43d995fe0ffc581439b87fe2e2a178c57d0bed06fe1ae882082630d7c0984185987a000c61f404d959a02d45a44049830a013402481c4807f00fc0df428f89520a3c37641f583de42340fa41a19f621cfa021c20503410106021804080a305a48ab804103de01b400a80bf07350106020805105e10f4e2df876c8697277c4e989db13c612841a541798b7e05e20d0c1a106ae0a6c0d183d8875f112c61d439b82d2479c77840a98042030c0544389894612845b0434b887e0ffa19cc56706ce46020fec44b03f90cde1f4844f085d0bf61b786570671034606882fc861f112c2208bf8860b0bdc50a428f8d9e0a3a17ec293061d0bee7198466820b041404642c38656117214fc0011e31097e759805704be3ab2147c37f160908e618c831f1705082625a90d901e107b610483ae83d3111c2c640f7840a09ec07b41bf808207120dcc46b002106de19481ec83330a6418240f786da03da043c1b7010d030e05f80c2832706241734181808a0fc20b0c15b1e01057e055803682a709d43ef4143873609ba09bc70306de16740c982fb0c9a07a2079c133051e02ea069c19f030101fe03f808b0059030e0618020815b15dc0b08220814f057c0b08468813b14f435181be8013029c1c483710d7e083c37e809d21a63f7c3268657001204dc0798f4922320a7c37881c4813b0dc437e90d30dae054c326809c814f1bf417d81992526027609b86850de901fe04e816d014e2c4c62081b9188a050c5ff816d005a011c5d08361063e0e543c6871b0e721e243d5876300fe30b4056806b16c902b61b8847c80ff02d42be840722a2024407680f1097202b411085f70bf613e403f80d30b761cd42a441b9813a108a0a1c449183502760b6809d014e06e423d8143162a117c624414382da00b405381b908f6050c035816d005a08e417e846c84730dc40358b19159e46640fe4143882208e458a8c49028630ba11cc23903aa11c4619423988222c3458c84a103ae100c39f87c70fa60e1c1ad8ed50e3e2b7c3b383951da219ac1918aed05be299a117c81702ad07561ae844b094202d42be822f2296122c20487b10e3e1da40ea422f86ba1f243e987630e3e07560d283370c7106761b886bf033906e60b6802d08f6029c57d90db1802301411781b9170e1afc1b8836103aa2ee411c806b17e908e61c3844b0afa075c3e487cd0ec61c6c0709143034a17dc0fc85b507a507561b886bf03aa2fd4112866303d50756146837d06c21af422584a1016a15f40eb84950f8e07e43ba82c2837300b41b886bf0cb63a8c2b381d5064e460c14981b905c2082c0b241d5805a05b422586bf17720df46d185b501c2450c0ea83e9251e0d2c24f41d595f600b40b68bf50582128405a81d7038a1f2408287ab05d20752117cc01180a112c5a581fd0ace3f7c79380108447082c1708014834b02d42be8222814f06945ff816d008e00b4117808718820fb424680a6834b00b4117808702da11fc24281a5091a1164053c205070e0d0c35f80e1228603e408f92230c6e0a7c03b80110c7a09bc13c849f04f608e4210832d014e06b20d2c387040a0dbc35f8ea31bb6168c2c88029070e08140709143027606942124485840a0e1c1a1828b08b21afc5fa8c0521b6128425987c70eea08142428b8705862ee4246c0d9042a069a1e1c083064204ba161c38706fa0f0c18a85b501c2450c1618278890b0e1c102807117720f0c2da80e1228609e403b842488ff4754117446b8b461644014422f805a0dbc0b6822f17fe31045b2804717420ddc17b878d0e3648e41f6846b188a11f62df849288d708bc211c16d004a1bf4016422f88f6108c0b6802d08b20dbc235847f091a0e0c19382930cb608bc751446b85fa05b4016846b16d611f4596835b0e7e128491c8b5a88fb196c7798b5b03ae1f4c38f8ed1072a2cf4191848514e511ae016816d093248e423e835b08d60e4a24cc02d06de196c751856703fa12645ed8383064e0a4c117c22f05a112661a9816c884705b4016826d0845124e8cc85f6891b0bf422c8c49174612a41ad8f57094248e46174229864a05a41498229230511f65d3847d172d12161948e5088ff31245eb8ed10f1e48e43d781d7185d11f625083fe8847108c250923917e908a602882291bb2081c082802088f709b401644758b7215ac2fb4459a47210421ccc44f07310bf61bc82fc85cb1b04807845b08b20e2c172446984a20d32233cde7083d11760b4928b03e5103e34c85530336467a1f6c44b24890efe32582a990160aa21dec6c31e85) (ReplayFast.packedGroup 6 0x12bc3e487cd0ec61eac39c804d181e03e402f82a1013e2c0c05a91510afa101c11083c10035027e250807f21b628cc22084af0f961d0c32d809f178213dc550832b05b9017e03f90db002a013460784a11466110425787cb0e861f3438d87390f921eac3b18b8f00be13f458180b522a215f41b080ad078210242fd83ab08460f942898549101a171a02fc05f171d03e660784a11466110425787cb0e861f2476b8c110f8a48bc2bc8b03171e1b34320809f178213dc55080bf82d20cac8b9409f85260c9c22f8e231541013604584a100fe436c00a8a33088212bc3e587430f923b5c60887c51606013405f809f178102fe08c84f715420cac2aa828122ae014403e864102561b340808338813f0db414983270706117c910921f154208a46b686c3031d013686d844118221f1458184a1095e1f2c3a187c91dae2e3c1b186d30ace0134021805f9782046418a805b8c9e2fca026c4a121b6110425787c91dae0d8c369856f0da21f14581836d0f961d0c3e387750fa625745a984fd1782046418a828d06f60b9c097812d031a016c04081010206038c09e8355008b02ac1f38201019a027a00ac07f21b61284022805f017e0a8400a86bf06d6013422081d70f8e1f243e68ed50f6e1d8c3d587390e3620b432d80110ace03e40b28bbd15d217ec05a91510812101c11091430922425c22b41658cb600441b586bf015103e611880a9a3060c9c2b08f2d23cd01361b586bf21b601fc25089eb145e10fc2be914f095a27ec3e38ed5105a286424c9143041604740b283a0802b02fc02f8045094201fc86d80a90882075c3e387c91daa3b5c416845d05260e0c193836901f2005402640f98816108205fc05f008a01fc86d80bf01f2075c3e487cd0ec61ce40b7818100fe03e422081d7016a1f243d587c70f6e128407091430222121c2b3840907c6124423b83bb08a210c2147c0b50afa17ec11086d501e1060622080b509420f040c0423188222cda0c0c4a107362d1a0b7c37103ae1f1c76a882d0f961d0c22084a115fe2ba456d83d907062b34070914302220f0c53080f501b7065c194816b053a036c09d85670cae004207cc4a113d628bc506843f0afa453c26584ad13f628643e483710ec61dcc01389d901c2036c07ac69b232d036e06d816a817f1284054844103ae122c05f84590f921f346068b0109960d8402687630e7215f48a88bbf034a0e1c1d58a9f03f203842da819704f102a64f58a2f08fe28c202fc05f24ae02a206cc293064a37b40ab8fa2802b39ac1708151215a0b4c16884db002902a602f80a900fe01140eb87c71daa20b43e48ed722ea117202fc07f0152011486d808b03ae1f1c76a882d0f9a1ce43e48ed70882117405f805f018603643e284ba81b3075c3e38ed5105a1f2476b845d01861f2c3a18a6101060c8426140c3865209fc0cb84d900260b1419d919480bf017c026c441009a2d441a08acc80bf030c0eb87cd0e7211042f5805f0f8a10ba02fc4a106fe1db42e08d7f0ce619b40eb87c91dae1f343d48739088222bc580836300d21b442bf827515ee1f7c042800f00bd030e0eb87cd0e7211042509151159a13ec58040bf95b61f145c640a9808a436c25084b10f923b5c045849a808b128403f90db06da02a405f844103ae1f1c76a882d01b201145de8411166e08141c380e12286376c06185b502763d541978e0d05fa2efa061c20504f23c8c0b78077093a1092022c36d064e0a4c6ec921f0706488402a8f41211201dc08d80c3008a460c1a1800107ed036603f90db094202a405f81d70f8e3b5441687c91dae110427e8bbd16f210449178b37177e08141c380e1228603641a1800d01f2008431b8077002209e42b380db8b6a0eaa05fc4a1145e10fc25687c71daa20b405f40a980fe036c22081d70f8e1f3476a8739105a03d405486550cc202ac0788083150e0cac2aa828100a102a607a836d064e0a4c6ec921f0706488402a907b023a046c0229183093a04fc05440f580fe036c0eb87c71daa20b40ed84fd177e2de42c281d70f923b5c25083630da2190c034857f0ade243c3e687a90e721f1c76a8441166e0a3c14b85c304ea1f7c2318bb5010a017e1f0840101e1017602183bd0b32017c02e8ec481b7128406d8a0d01fe27ec1bf85f50cd619dc50c832705260e0c8448dd9023a046c0ab808d0301036e26580bf89fa2862021c27d040a0e0c1b684cf01ea02fc021835704de036c11844fd842a072409f80dd01ae023401c8e588743196c1d0445f87060c9c149921f06ce488402a90890222020c095810108bd13ee14b86e889f32b1c3e28a6c83270c6c0c944f78232133227ac6770ea513c600f843513f1124e06b8156852f12c43e48ed706c61b44129c4ad0f961d0c3e6875f01060a5c19082ad0566094c0e3433d87fe281a013c3610642056c013821f01560cf424944ed95a63f6c5b944eb864e196c90f90ad00aa055c84444e194362bac5e88147003d137e191831f14f5135618f84d489b7082c14f44d586322dea266c083063604ba263c35d06b6279a261c565025d13061af8e0c897f065c0f944bba2a22a7a24dc82f146112661c08f86892b2f9c3e28af48927499c0e2448b8f8a2bfc2028ada890b00e409e447f887e1f121e0c3c1012111f60458c3e868312841a0434f94b23f6c4fa431796ee))))) (q (q (q (ReplayFast.packedGroup 6 0x129c2508441095e1f2c3a191bb09fa01141c582710b6a17842ed80f9003e13dc54e81030656032432f81228207007c27b8a9d0bb6178435986a5024503e622080f881ff095c0f94081821638e2022c36d23aa128403f8441094e12bc3e587430f9a1c6c3e48ed70f8e1dd43e9838b0d82047c335919f0b6a08541ea911f022201144aa8b51177e30345c684f7062a19e433884750c9e17e42fb8fd109ce054a022c0ff063a007c5c5837b062a0a34338836305ce04bc09683db0da21b4c0408103027a19142b780450295047e2508441094e12bc3e38775023e2d445df80791719047e2508441094e12bc3e6871b0f923b5c3e3877501fe047c09b831d171503fe07f8b4e826f128422084a7095e1f3438d87c91dae1f1c3db8775023e23b45bc8b8b023215e42de847508f21b342fd845509d20aa40d9411f894e101403c801e81ff48bc5944079823201e207cc57907550346149810f0caa4304192823c8087010c000816d04da034206cc66b08f1034625084a709621f2476b849a8087000425084fd008601fc50c84a7023212c43e387c90f9a1f2c3ba8ed70e361d0c8dd8a2f087e09b45188579213a1b3419783310c82043c0bd89d9063604bc17381bd0bf501be1bd819280a316d4138404389fa0004250816d094e12c43e387c90eea3b5c50c8a0d00860dec8ea89fa80870464019866b04da44cc5188701245e28ba020c6fd040500560b486c106ce460c1038385052648840bb817500de055c8cf80d1223d000600a80410086110403f84b5094e1f4c38f80510002017c1ca831915ea12540ea9257003d01b676880f68003014400a804300fe110425a87d30e3e45c4253804101f20e0407f829306d239ac1ca831100da0364105849900020544168406d80da13e207fc0f900a200540218441096a1f4c38f9171008203fc18f8ae7150a030c0ea8bb081ff005402184410e5d03e602880150086110425a87d30e3e1f2476b8041013a03e4036c6bf06d201b207cc3171e7e0fb4592409d80f602a459a4051802a010c03f8441096a1f4c38f91710f9a1c6c253804109fa03e408f80ff00e20e5418883191526007c5f3865b04f6434c04e8050823f081422084b50fa61c7c3e48773047200741c3811f06860a2c0a08137176105061ad83cf003e050477d836e823f047c5c1817f1765047e1e78585003d03e622084b50fa61c7c02f839506220c645a28f3f05ba2f9a02fc2390729010e02080150942010c02f816d094e12c43e9871f13ea100c51240f795ea0fb45a2405f894203dc02f807f144a129c18c8119096208d43e387cb0fa60cc41af87750e861c7c1738a59025e04b48b8818700fa04044f182c30f8103de02f8239094205b4253823506b6285a021c041002a128402180f706d203e40b684a709621f243e98ed70e3e0d3c35f9183041603648b889e281f3010c250816d094e12c43e9871f13ea0fb450440f7802a0104250816d094e12c43e9871f142e02a618f839480f70ddc1f682f715cd010e8ba816d0942129c25887d30e3e1f2476b80a90702081450b835b008629641a1829922e2278c07b807b0369010e91786d30086295a054c16d0942129c25887d30e3e285c23682f680bf0dd4512404d85260e0c1a1820706ce48842754041802a1284026805f0882075c03f876f0e9e1f343e986770e361c7c8b880410152297c19580f91596059457992570cb61f04751801f0032027407091432446047c174807703763c740f9416588820f3207cc40b1e7e007c92b8af2815345d4026406da4ae027a020c1d70fa61c7c8b884a108821b3c2da807f0ede19dc8ba804100da076c00f801d06220b72036c7d30e3e12a40368071168603e4548406d8f923b5c07f8a6f16860cac140855509ba1904028404183ae1f4c38f84a1088201fc3b7867708163cfc00f83950622076c5488169050235b42aa81f700da0104047405f809a00541bc84a100be05b40a6913f0cee1f4c38f91750c7227a204fc65b01523a8a02fc04d002a0de4250805f013e05b40a6913f0eda19dc3e387d30b6a3b5438f913122e213c407c89d6813f017c35f804d002a128489f87d30e3e44c4774822922e20d2a02fc4a9002a128404f805f00fe053433b8a2309822882038c35f1c1a0fc202fc015013e0134250805f14aa01c421f833c81a7079483d409f809a0054250816d029a44fc33b87d30e3e027c31d8a22813f128404f805f01fe281a04fc293094244fc3e9871f22e23cfc4f08229064e487c6b686c301a5017e89f82cd0fa5013600a84a1009a11040eb807f0ede1d3c3e9866b0cee1c7c130805f02ca027c5718ad907063ec41ff91711592297407080da82cb017c00a804d03ae1f4c38f82610942110436785b500fe1dbc33b84fd16fe0ffc8b88b2714ee03e607083871e45017e0458015009a128422081a1002a013403f805f06be075c3e9871f04c21284220876f0cee02b627e8b8080bf027c00a40438ace010a026c01506f21284026805f02da053489f876d0cee1f4c2da871f141602b40ed8a13087e0ffc8b889f724ca2752056d13f0fa61c7c1bc863913cd027e250843280bf0de425484a1063e0d6c11a404d802a12840b6913f0fa61c7c13087c91dae0534339866d06f20c14424835f00d21b442b7801b8afe0efa00ac4a100fe436c00a8a330882) (ReplayFast.packedGroup 6 0x40fa064c38524ed027e1278e4a80ef1a1c0aa40518702065c19480550539005e12886730cda0d32006c00f0162083c05880c9001e000401680d3001a290c5fd8319003a46ec61d400d801e00b400080c90162034c25181030f921f4c76b871f02fe00348dd809e801b000400780c9016200b406984a302061f2c3a187d30e3e05fc51484f7152e0cac1b4816900a2447c00b800d24be0084911807701fd014654b805102160412069c4a717a22edc251843b06be1f243e98ed70e3e09a426e81df22e2159c3208b3b15160cac2eb84e104f6060a058c00f04da01fc25380c9001e00040588b7b173a2e14251835f01a502c603f84a701b6046418a80e306b60dd41e782350f0e1e3c24187b70f5e11e405880f58cd61c0489940e380fe134451481030f961d0c3278be881b72f445db8a1b09460d8c26a801d046a2f3c2eb847081a7135409240c9a2ea003c136800f000200b48c680b10f921f4c76b871f0192034c06d8b9d18760a5452140db894609a2069d18d01a60e5426f831f2476049a069c0d316563cfc5ce40d3863e0bdc1bb89ff003a2d7a064d18d01621f2476b8bfb09fa027a058c103096a128c1d78592813f2fe40018af8801f00040078093187a2ff404f8bd3063202c204fc001001e024c619809f01a2024c0008bfd001e30f45cf831f01630074522409f97fa129c61f835f08761f243e98ed70e3e06148f18f3f22e22c445e98b6324762ad2049c00f0126027c000807f01522f3c5db837901623a8c3338a1b089a00743e983110e3e474c31c8aea8163135400e8a1a815312a41be8677012e120c2fa409f801e024c35f83710152013404f40a9801e024c000807f06e212a40548379019202c4507844d003a112c3e984df08ce1c7c595863924762b72064cb9b016309843c787af04c612d2054c371095200045fc8b850162120c3868a290ace0c3c0fe84b516921f1c3e587b70e86450c7db80a8816300045148bf902061f1c76a843516920c3c3e58743170a0dc407a80a9870603848a180db02220f0c54b40938002003c25480930906128c61d8c3109a202a425191750b260a545ce40938002003c01681030f8e3b544168093003e2f440e08bb68127000408187d30e3e1f1c76a8093086a02c45fd8b61029a45c4130866b15660b7c5ce40b18002040c3e48ed70126000c0e084fd15f1024e2548bf918760de416a400f8002024c00784a308f9024e0458001001e128c618848309022fec0498b9d22ea02a65e88097905a046427a4093800209843c787af096a07c452140818bc61332007c08b0002003c0408c33187e040c1af87c90fa63b5c38f84dd23c619045e9838301260da4193829300323b2485682d116220a7c1f6822316c5024e00080a9173d02060078001010201fc0a68677060645d45e8408186f217ac000807f020605343b687c90fa619b433986771dae1c7c1308b9d11ea2dec1af84dd04d20e44277855b09be09d406187e916560fb42c340718e3e0982007c00117fa003c000807f02061f1c76a882d22ea2eda007c00100fe2e1408187c71daa20b45db84fd15f22fec514893702061f1c76a882d0f961d0c3e6875f0f923b5c1b180690da213bc3218571012e01c400780931691003e49b81030f9a1d7c25485eb06fe35fc3b6867304ea1f7c0408a97001e15541948ea08103056c040409786c601a42b881030f923b5c36889370ec612a435e8321054a0abc54b80c316920dfc0fd8d7f253e08743398133026a02c40718be903d20d5404280cf055901c61b180690ae2040c3e48ed70da228a449b87c71daa20b43e587430f9a1d7c038824d0127030c54b815b01060f0c0e381cb022e14640ca80e280e30d8c034857102061f2476b86d10c8613bc514893707061f2c3a187cd0ebe1d8c3e384a90bd62d241bf8d7f0eda19ac339827507b61f7c03880ab043604f41a28081152e003c2aa832924fa390c7998e648103020c12981cb088e150a038c1fb0d7a08740a782b30d6632da02ec1fb051a0d840ad806f046e1dda021c27d07060db4102805c80330d9c1c1832705263b2485682d12442487c14f805501a500062508071000200647a8869b1e3500660008043003246ec136807f0942040c3e48ed70f8e1dac25383951da20c7c0408093087e0e241bb839d0666025c1f68af2812f1a1c8cf85b50756049c8b28096812713b41f68b20810311a479f84ec8033128400c80718f1e1ebc081807e8033000402191bb04da475403f84a700e213f400c80c9140e0d4c5a14019a3aa46ec03f84fd24c609b425384a1096201c408f87cd0e361f1c3b5838b06da45c41ca8ed10622007c5c08a91087e05a409185b51eba467c34c869103e6020400c92230125048e1ca83111bde17e4065853d223e48d40f9411f863e0bdc1bb80c9003a281a038c4fd00e1040e25384b081f30b040e240c9a3aa2dca00ac66109c60c9c00a91e680a319840bd404586ee0bda021c0010942010c220804500fe129c25787c90f9a3b5c38d826d237611040648fdb00a20bc2064cb0115fe014418e4045800209b4250804300fe110425384af0f961d0c3e6871b0e7200048dd91d509fa498c02280c9177e303408c84f7153e05a419580f90b6a17e42fb853d0ace07cc03e80f1025602ac080916a81f3467c7ae8691017d0326000804300fe)) (q (ReplayFast.packedGroup 6 0x24c01740358d6603f2017c00d05420014017810f05120cfc01a800703d500be068802d054200148a180e11c3a19841c38369021e45d419f8705005e001c0f58f9b05ae13141d981710a023f04206901103da04ac05840d1854200148a1810f00d60e8407c40bfa056450a058ca8901522ab2049c2a1244e0012017c35102850056360900e80030fcc00040058126001400a8b29005e00045a4402f805e2d3c03f84a713f609b45a884e522fe2b32017cb53005e01fa049d1bb000a00545948b53001e0bb4016802f815245d459b40058126001401780b1015b057436087e28127001400a802f04da283456d8b8d23762e2c27284a7170d00be0028015005d01360f784d7027100be5c78a0d012600bc1ee8b8b086a112c6c8402f941a2e3c56d802f171607f42bd8567090e2e32017ca0d171e024c56d844f03f60dfc4768f631f662e342518b8702061db42fa80690f8e1f243e685b50b82170c33685670b021dac3b1873921ae09d481880cb0e8e02ac12a821d01d600c40b34005805e0054026800d00fe129c13691bb22ea001451889eb145e105c513400587d21b0424f833f23760a141c582e50caa043c084837308b642940f380ab05d209c412b84390336001401a8a9501060822036c435105a2ef2017c015001a01b405f802f005a02a4056800d06fe128c3b685b5067e001c15390d6805f02fc006802d06fe00bc5188a2f09460f4a017c33f015200bc25180ada2ea2efa017c37f081635fc3b6801f0cd616d41c18327005e41ec24980ac817f003405f802d146630441ee84a302061f2476b8b0303f60d944da86d30c82159c3e687a90f921d8c19f83e9089e41ac89383a90156030410e81590322037421883bb04ee2fca05fca33181e304486d84e522fe2c0a056c3c7251d0276042844701e1025e2e883e906e603a402583b3083101ee172881480db0cfc7518655082a0672026d17f0019008e34184f28033198405f4015809a003400a8019004627dc1a4820f13ca11b431c878f0f5e27f422284b48047006400a804d001a008c91c8377098e0e4c3c38ed5086a09b450b4023801a0d241078ea30ace01fc01189f50f0a12e2011c4a701520e7c1ae917513d1006600a800d24720064026844b002a01b456484b50fa61c7c1368023013901b6225800d0d7e0dac32d820f1d46159c25a801d07561f1c3e487d306220c8c2da8ed50ec61c7c03d8ad700da0d74643407b9d46163c1b586bf06f21d9c03d86390cd60e0c8c18f412112296c1f591a502dd01ee31c8ed11595006600a800d2472013422580150032025c25a87d30e3e09b403d4097889612a48a7839f0ace0d6438640198896083c751856703fa12d400e87d306321c7c06880f6802b013400a84a3012e05044fb80ad13ca01fc0a7810313f21f241218018815b128c0018137104d025e00a835f009a0034225809700fe129c1068d32812f025c0268015028e2b24016814f22ea2b2a04bc04d059e00560268015142a025c00e83190159025e50a8b331f66077c3c787af01fd0056026800d012e281c0698a5902ca01fc00a8a2306323b4408c878b02d305743a18ee482cb0ddc15c83930f1e1ebc25a814b888a28ea069c4a9073e45fc15c4097809a025c00e831922ea2d0a04bc00d22fe025c1bb844b06d212d43e387d30ed61c7c31c8ed1072a2bcc188851f0d0e03242da80d2812f00348bf8377012e2c9431c80a598561e3c3d782d8812f12a4766839f106a1ebc16c8b0a809b052c04b8383014a059452a8a13140a1afc193829306d6196c02686df13e2159c1ae83ed220247220b2c00d1ec645d450a40a58296025c0b2800d02d20294598923915c60fb43c787af05b22e4a052d1a90d7e0e0c193829306d6196c1a48ea3230642f42d0858f04220fac052805506123d040d4816f833e404421b41698296025c0b29175175d05960068f63001a46348ba8b3317660ddc254844f01fe1f1c3e98ed50e3e1bb48b881df0b6a2a0c7d88555050241fa07fc2d91729025e0a5809701fe29545098a21041e053452b40ff8116288c0a691bb14b1025e0a5809701fe2ebc5bf814d04da2ec207fc165001a0d2410780ff168205345ba40ff82d21e3c3d7807f094e040c25a801f090602a407f8b2282d33b441f68af082cb2f8c76881518f1e1ebc16c8c26812f025c00681511ec62cca0a8c00d05da2d0c237800d05da0b645ac40ff8872046418c81bf0f0e1e2c3db874308ee04bc1dd80e7203e16d41fd4097801a03fc04b87d30e3e3b441f68b811b1e2b6204bc00d01fe01fc253810309063d8c5c0809723762eca07fc2ed00fe03fc3e9871f1da245c41f68a9115e605a414081d081ff129c176810305b2120c5e383191da2025c08c878b0e8630ac27b812d00e603fc0d5414b829605440a09175166105460a0814b231a45d41818b348283128c3638140829705440a5801e82a346ec55b835f09460b1c23d414f894e0dd41af84a3063208d20a0c1411e7d0536054807e82970dd41af84a30d8e0c641c781418f1e04de3d78103005904ae74482ef1b65049e1f4841d1f3a411201ec03d0f1104961a2904c8247032c0ab911e80a329fc1468a8c80530144014411f819608ea085c567087217da024c37120360122082c25908c103fe080803481c7056c71f40db86f207fa069c1f922ca) (ReplayFast.packedGroup 6 0x457e8c0917ee42fc5a6405980022bf41228b8880ab00042c44047a47e06fa017c583016a0fd47ed401d80022bf460386c7078a2fdc2d780b5213a110c76c84d3104a14f41d487651ea2358400e86910826019200ec0b50afa0882007c0010481001e0008046800b00045e690bf15dd000e000802514590006001800f0002489c00e8055000e000c007800100b601ac1bc84a9000a00bc02c863906061e3c1808bae80b701540038005005e000c007800100fe021c05484fd16fe07045c0401d800a00bc509800700aa000c0078001038201ac50a4007800a00bc0018a1717620154000800f0076113400e87d304720c8c38f8a8524762b9c0a38bb3044a19640ab800680ab01fc02d80a900aa12a4002802f0006003c0008b8b16f213f456d84e500d62e3202dc005005e000c5c74055800a00bc50640058002000c0079227000900ee06a8816800b001418f807f094e00ec1bc826108d61e3c3d780750126048c52a403b894e001418f800300ea00ec629871d087500ee002831f0006007404e8a58800f000c00780010022001c2c785a100aa0b22003c02f0006017a002c005000d004e190808302b6366c3598d9c800f000c01d86c706c6004c25184a9005e003c00084b100d21f242b38ed700e2016c00984a900760004001800f005e0d8c0348567094612c403887c70f6e132c1f4800701c2450c40b900f06e604442298477077610dc09d83b3245a03140d38bb5177a03dc574407186da081406382150492091c13d83e905f5016e0588afa8077000c007803b244e000201dc013007601d40a68bbe807701fc01d80130952000c007800100ea303422584b50f8e1f2c3db874300b501b61c08197001a49f4062810d01d1016e1c083e901c2450c40b8111023a046c1e18039047e2a7c09e8f2f032e0ca41a2845301b20c1a01dc16d0026132c50c8003001e00bc0008a31010e27ac1b88049044a198c386858f00aa00344ec8289076236ba009c0030002004c913800e8027004c0018c0f00762f0418a8a3308f6128c001800f094e040c08c80d10f9605a4581403b802611ec0018c0f1466128c25380d109fa2c0a009c0030026003c7b18c108027004c0018c0f1822112c01d8bc1062a01fc0018bc1023212d43e5874300b500ee1b88003181e112c0078001010e2c0c25a87c90ec61dcc11286630e1a159c2c7802700aa00345504013800628ca006c329002608bc866400180020016001800f089e01c2000c003001e0fa4000806d001a0014150807f099601d438280a5050a349c0e684611afa39dc70a8e9300760ac415987951cde39043ea8217039e078c0f08e531d1242046d940a580fe003400284fd166e02745a14075800601d4007406d801a000c5ba80050006282414a8b52801b000c007800d096a10e40368071812e0292036c003001e0034038807f096a10e407c844b0206128c002813718190036001800f001a0dfc25480050f8e1f243e98ed50e3e1bb413085b500da113c052d0d7000e0a9c06283b5208900de83583b5006d01b603f84351dae0fa41bf86bd000a000c03684fd050a2bfc1b080750e0a30346938d2509461b44230929f0556385203ac3e90d7e0dc407c870d082a04e2038c07f0006003c0388f6307ba113c00684a9000a132c04b901f21ae0eec03a80a5090612242518a31144627cc18f826101760e0c3c3828b0f6e11dc8a083c7057502960388003001e00140068f63012e435c1ee844f07d2040c3e9871f04c227ac518836100d2001c2b382a7018a1072038c07f001a12a400280a5094601c4518810914a901c6001800f000a0034254837f06e203e438684390ace12d47078070814b040c0bc80718fa601c45174037800e0a9a006c037000a00341b184a30d8e000c007809721ae00b408187c91dae1b4c0038567054e03148934037801a001401b8003001e0d8c25186c707d200b42538103021e1f246078ed709ca1b4c581856702ba031c15b4037801a000c0028a33013a01fa006c0370006003400280ed182202940224037801a0014001803718220a5462940378d7e000c007800507d203e421c84b50f9a1f4c39c871f008a303c5f98037015604e623081c481db000c7b1800e801b000c52c8a33000a01143c787af0006003c25a843901f1000e00180051c3a0032025c3990095000e8dd807f00060274136800301da04de18f8123803a05441ca40ed84da000c52a831f072a1e3c3d78093812612d204ec4a3063e1c74081404b8e02175c025400380fe09b48dd8003145e30342518363001a040c1f482e50f921f3476b87390da6159c20f8bef01560272001c07f094e09b400683e905ca000c22580ad01da128c1b184e5096634cc3e685670e72107c0af8af681db112c136800d05ca0fa425a87cd0f961ce438d874301da2efc18a81190c9e2fc2001c00d1462128c1b181030f923b5c00186d303ba27aa076c44b019216d42fb8567083e031405580c1024603b203cc66b00f1012e22785d51f6a1bcc3148681009504ae7d6817d027900ce335803281030204037410f863e0ddc235410986b60e7a07fc35b1e1d025e227809681fb001459740f9844a067207bc4a7082d01660178fb115c62b94251805881d30d1409e40d3905a0e5c1e740d1889608ca058cc0300063002049c44b029500be006917f001a))) (q (q (ReplayFast.packedGroup 6 0xd6c1bc831f05ee1e1c3c48ed501c603e403f84ab1dc23ce433580a7060e0a2c04f84fd0509027e685809e814f03540c18379015205d40e882f70f0e3b5407180f900fe12ac79c866d063e0d6c77085c30b821dac0f880b703aa061c27e8151050a01240fd80f31c76095406680cf014d038e03f80b7015203540c181d103e205d41ad831f06f20bdc3c38ed50f1a1d7c1b886bf004a12ac7708f390b6a19ac05e81870346065c09b82010106071c6d381ef04ba3c9c14d81b8817b0e0c1858307027e070a010c1570332008205bc1d10d660092054c00703a102860c1800302b247540c1800302b208540c181c5000e05dc8a1813f0006056406c81c90336026e26581a881233a142f78e86811f023c084809b23aa07c2047c18f039e0c8c0d8810901360a1c04181f1000e0e54047878d039a1ce40488443019603c488f80ab09fa40ac196879a813705940c781cf064604241ca80070f1a05c43af815b017a03a2048c083012245c43c3878d0e7203ac03f809b016a059204dc58503ae13f40d08119059502460038171063e073c221826a811f020c0038171063e0f740e791710f1a1e2c39c8743011e1124074408f81de03c406580ab011e38040f8408fa23e04441f7815c80e3463c0f8402980fe1c04003817106b60c7c0d881e3017612ac2658ee10412068428d866d0652030c0eb85c10052188430a8e651cce139c0a984628053001c0b8831f0176132c0d080c303ae0de419480710ace185c73184fd000e05c41ad83910f0e1dac0b2802903f612e40c380e504a901c6003817106b60c7c05d84cb0342030c0eb8383065212ac104866b1dc216d4047828102ca01c40e690d7224e028406e80c5040d023e31385b50baa0b8c05d407186ee05c417b878d0e7202d404880e880cb0c6418f81b480bb017407b837f01b101761bc83770151016e14281f70b5e07b46f580e51c090166038831f0309013625282bc803b1af435d80ba802b16840ec4003838a001c0bb80150352000c06c84cb00fd000e00a81c5000e05dc1b082130bd6000c0f3857b009a387400e404d80060714003817703521bf403f8119062a084c14280f724c6016c02e83730286103c3598029809a399a00ac5eb00060714109802903e2463c02d801508b6016488f80dd039501662f581c5042600a40f8918f00b6001c0bb818f05ca03242ed85e102c6005422d86c1050a01641f480f703f616d42bd8361027e047411f90a9024e107c01c8185202210e40d785f7006a1fec03287630522087a02cc3e9068e028c230813c80530714003817706c2084c2f5804904da03640148059011e0a1407b85bf01c638fc68d8143065239a403f82a309560e9a047c2130006450c070820b034e00fc047827305120ca40b58699097d023e12d819705e636bc0a1405980520dc435f838306ae01648a180e105fe070a02cc37107061afc1ab828b005209b406c86bd038a001c0bb8361042617ac14280f703f616fc1bf8d1b023e026a014c26d01b21af41b886bf07060714003817706c2084c2da80290196038413380f706ae07ec1bf80b70516123c11d4029838a17ac109800700920e0c0a2811d00b20a2414283290bbe17940148227097e00fc047405984da036403f84ab0b6a071410980070092026c099820b04ca069c01f81b70286016478041338b6a0dc407b837f016e4664101409b84da036403f84ab0706051410981c5000e01241b886bf02ee0d840c882ff06ae026c137828b01ee0e9c1bf80b7026604d46908ce70406033c33686730ada029a0e5c2130bd61bf40f380c906ca16d46fd818d084e08fc093403d86ee07ec01e81be817b02242a081ca80af083412f80570179083612f820d07ae0f246e5420d9b8a0f44757420986f2432a103c157240e0082102d1410615080e2df8da301ca001c115836102ed080601f904683ff07740bc84cb016107f60e881090af206f20fbc1ed0b5e39fa0f9c0f7031206a2028c35f1d810006000805083e300041e241d38002074a0f7c00104310096000802483db00048ec41eb800247ca0f4c0012371079e0008f1683cb000448f41e3800226b20f0c00110c907760008a1e83b7000450141d780022dba0eac001134907460008a4e839f000462641cd800230da0e2c00114590706000897e837b000451f41bb80022cfa0dac00116f906ce0008bcc835700045e141a980022eea0d0c00117bd067e0008be0833b000460d419b80022ffa0cac0011881064e0008c42832300044a3418f800230220c6c00117ed06160008bec830700046034181800223e20bec00115c105ee0008b9882f30004508417780022e220bac001175105c60008baa82df00045d64169800227ba0b3c00115dd05960008b1c82bf0004587415980022bf20a8c0011635053e0008a7e829b000453a414b800229a20a3c0011519050e0008a9a8283000455f413b80022b0209cc001155d04de0008abc824700044ee410f80022a9a084c00114a1040e0008b5c81f300045b640f780022d32076c001186903a60008c2281b3000460540d58002313a068c001187102ee0008c508163000452940a980022dc2052c001163d02760008c208127000461240878002305203ac001146d01c60008b9080d700045ab406980022c22032ce651cbe0f2c730405f80022bbc33b8b1280b7) (ReplayFast.packedGroup 6 0x24033803a80db0d6c1b1818e8077022c066803b019a0e543c58743010609ac065838300c7051402bc11100dd00ee0c780570b0600ea02bc4a50da6209441487390e3e45441ca803b89fa0562017c01700fe000400480cd003e110c01781f1007603242bc84a506c60fe2017c009003e110c1c18371005e009437e8371003e017401a80f701b216fc25591991b4500d60048083072a09ac035878b019602ac3a1813d020246bc02b402f8012007c221808301420e54035878b01561d0c09e81010aca015a00bc07f00020e0c00480cd0286053c09c835b002e007c01283950f0e1e2476a87631dae0bd40a086fd02760ff4255814d1dc2038424685b502960a2471a81a4802f005c0458140802f04e40a180010012033401784fd0295000600080170286053c0a383cf0f0e1dd403f83a5061a03d409d4017800201fc004832d019a005c2c2914301c200d481582c10f3618842144017801201b400b806302ee06a407b828d0101005e04185eb001e044408b81190226450c0d481b503ca06cc0dd84a501fe1e243c691bb1dae1ce40cf826901e236dc2bf856f015e02cc00b406d865a00240668439006a01b408c8067036500d62c2914301c240ac160803480db0024041832d019a40ec03181f31c423682031c5eb001e1b1c06681e900da01163c5874300dd00061968009003e000403f8045088605ec0c681b301a6046418680d1092e19ac0c48f5102050116066832d0012000404184511cc636e405f82868003007c0668143029e04e40a38001072a0d6c1ba878700c605040228289050e01cc8ea813a80e7482c03f40459daa050c1ba8009003e3434685811500fe05341fe8045027500de3138037003d01c602c806701d901a608c806e806300c40348dce80df00e4097406d85ee0e341af817080cb01940d4831502ed01ae125839480870f7c02140698a82010a033c43d00850166224804280af0c8c855402187060082029c383040d013e02783b908ca0eb2025c443051d011604580ce8077023c0a04025804a002201cc0850085001600281ba806f3a040488e810be217cc7454035835a00d41168ddc806b039c0728d8a80630224021402782ee066c04d80d88033015c021400b800e0026004917502da077400480a90032002c08480310cd607141af83190caa02ac1c89133233e1e243808ed7003e009c17a81bd22fe05a425c85e703b500c600481dd023202a400c800b021207141af831907221e1c3ba82eb051600d47234027803e0424004857b03fa45fc0b440198162077400c87871daa20b403f4019801604240e2817f03b9002e0ee800b0162009c0b4807f105a20dc38f8018804f071418c835d01b601fa00cc1c5001200648b881228017083c004c009001605b427e81fe801700241b681c502f20e8c084802703b601143c387890eea3b5c005815d037a48bc00f8701231a05b4899807903b9002e0e2817900120db41c5802703b601143c587430f123b5c3b987870746042436080ad037a48bc00f918d00e605b426481010eea07141bb86bb06da084c0bc831f06b607840ee80b9051a03ec08c835700de0ad432282e7025207e404c818b00621ee40058746804f4754004c1c502f20c7c1ad800901620de41c8878d0ebe1e2476b87730ec605b425582090cd63b842da81ff006e05a40258039037a3f6c08483710e1a159c09f802702d6048a01cc11b023a0e0c0b481c502f20c7c01d806d042e08fc0ab8039024604f41da815b068e04fc029827900fa061c0e3404ba28600da004c03700960024084404b8096007c01b8169038a05e418f8121094a02da025c5d7006f05a40e28179063e076c01b801f00ce04240e28179063e06fc3c38ed5003e012c13680b0809701c47664037838a05e418f81db01160424098803d037a159c025844f224e01fc06080c503fe0e0c0ab80370289010e0c281d301aa024c02181ab01a60672021c1d300ea001c06a809306f20bdc3c38ed500b2038c04580e900fe12ac37685b5008601ac27e8069230e00f4043856721ae113c01b404380ea038c04580e9008601a48c39227010d038e0e98075000e0354049837905ee1e1c76a801f03e201fc25583fd0dd61bb4035866b0b6a1234070816b00d20124144810f012a058206ac0e30e02007c06a81ab06ea1bf40748063010e03ac70e806a81d7038c380801f00ea03540d583750dfa03a4031808703a6001c02c8067015a01a2071c0d50356074c899831300fd03568c68075000e01640e9801f072a1e243c68ed70e360354074922f0d0e021c07184f301d5038e06a80e900ea1a1c00f81d3000e01641ca87891dae48bc04380c701c503ae343801f02aa03241d990290b6a042c75d40e380d2019c7a8806a81ab01d4067c6fd004903360668323064205da066c143063e053a05bce1d037902a61ba81c4814f0d7c1b28158813f20b4016409da44e0a0a038c4ab02d9003e007808b003d003e0d0818f001e05c40c9801f099602ec38083132265007e0e88071003e027c0c1831506ea0bdc3c58743032a0464327809c81330ad404c8128813f02a40ba4071813e46a40c1807101f202a40ba80450f0e1dac3c4831f06ee027c1c180b7039e032435d86870b6a0cd427e8151050a342c94f407183a2009404f86fd00e1027e06a86bd070602a40ba80b70306)) (q (ReplayFast.packedGroup 5 0x2c0328111002a004c013401584da002c00380150222019400f806f0e821d0c76b878b072a05dc0c7922f015a063200ac00b000e0444032801f0006004e0228394802306ec005c00b231e002c8c6800b0002009427e801101ba035c01186fd0d0e03241948077081e014c213842d085619741db81730a1e00647ff802a8023002c88f811d022213f4142801f000645d402a8009004a0004360838300461bf4064832900ee103c2da865d00b207d408282f9006a00ec03d85670bee1ff440187430e3e01bc0ef831f01f900362b3844f0291002e00a805d001a004427e800b0116005c05d816503ae064c0e6835d09560e4c3c3878d1daa1ce400091750dda00240098171016a0c7c0238567005216d43118439007203c200bc009001a004427e8007002e05f48c3817a802f0044006801500ba000419481b1001613f4009807f014e022c00e8383063e0bdc3c6878b0e721d0c00b815f00ce00e403791b101dd005e17b878b0e861e1c76a8789063e461c08180d1038200f425580170dda16042b8866b0ce619b415f87e108c634bc94f828b00ae0c2200ac00b01860002009c5550001004627e81590016022c0c780010012030c07b800d217e0632006c00b00020ca404b833721ae0f1c06e813f0409002e00f807f001a004427e800b0006015400d831f09560e7c07e4011801a0004194800b00fe028491d8197003601540188397005d003600f8001065200240f880251e4e0044005807f0046004c050923b032e0e5402a87870f121e3476a87630e721c6c01880a50096034411280150d120032009c01f001207c4012800b0706017427e800300aa0e4c3c5874300c604fc03f84fd01ba035c142804900260f1c010403b801204fc228805a806b028c20d400380060562010c0010652008401f81b6806312ac1bc80170dda19ac2da80bc805f0e4c1ca837900370c7c0b7401789560de425b8f388003002c00d8001002e031c0ae90452052013a00bc001002e02741444017801200e404a80171b65006e000844f0002002401c8095004a006c70e8f47002d006e0128001001200e404a81f124720a2400bc0cd0d66369a009c6b31cc2389c239869b1cd900060058009002e020c03f800107060334009817702f6006c00f844300d602d40be836d0069006e0c0808b231a05c40b784a506be0de46db866d0ce60b8c30e80510ab6006a009c009002e020c0668013003e0094228809500e200c43588db880270334004800100fe005c017818d011607348c680d10c761e343c587430ebe36dc335808309fa057c0ad81c7030e0254037801302220494095402f802e0004017808b00da) (q (ReplayFast.packedGroup 4 0x12948c382bd00be159c2ad8281006e10e401c806f002e13bc3684017869a0afc3d287e100c2151402140058006489c1ee80048023001c00580108027001c006800b00061c040134011802206d2006c00b000e01940018013002e003491385d901c20e1c13f9143097a037c2ca82c1068e1212006c0032376002c0f5808b005a17ac00785630f161d0c0348005800617ac005800f036a059c0dd8005001a00f200bc0030bd6002c007800700260d7c8dd81eb011600b403285550502158c3c38ed5002e04640da819f05c616d41ee8625002a159c0264017800617ac00781eb008a158a00ac1b3105a0342009c003011600b48dd80d9001606a40bb83a50ef61d1403280688023000c8dd80030bd60b6c007817706be022c0b791e30f0e3b5404f4003800e007c00880030016009c020807f0022002c0d48119000e009c05080f706f605dc00f8003002601b40c7801502ba063200ad22f1bf6207c2da87750066467a008c007004a007c00a80110e0a0e543c58743007201640378ad104d500460038015072a1e2c3a1807f04da01a41ca878b0e861e1c76a807f00ae004200ac00b00c9004e0098015223e041c086808c802b004c003800b00ca040403f8027072a1e1c3c58ed50e86004408c812c8023002c00f819f07fa450c0084013800e) (ReplayFast.packedGroup 2 0x48001000600343808013000a002c0f54005800617ac002800b001d00160058013001a004400382f70f161d0c18f8003011601b43808555005a01a417b878b0e861e343d487891dae1e1c76a831f0362000c2f581e5033e0b8c25585b5041219cc3368005002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33502 : (runProg 6 (evenMask 217) (s33502,get4 s33502 0) p33502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h72 h76 h80 h96 h103 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2282 106) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s33502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1056 29),(R (R Z4820 u72 72) u107 107),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,(R (R Z5739 u96 96) u107 107),Z1943,Z1943⟩,⟨Z2869,(R Z7107 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z152 12),Z4258,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1240,Z5348,Z1240,Z1240⟩,⟨(R u45 Z2297 45),Z6036,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3026 124),(R Z7663 u24 24),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z459,Z4454,Z459,Z459⟩,⟨Z1404,(R Z5462 u96 96),Z1404,Z1404⟩,⟨(R u113 Z2552 113),Z6432,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u124 Z3295 124)⟩,⟨⟨Z932,(R Z4602 u112 112),Z932,Z932⟩,⟨(R u93 Z1590 93),Z5596,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2752,(R Z6688 u64 64),Z2752,Z2752⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1118 u24 24),(R Z4845 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2006 103),(R (R Z5779 u100 100) u112 112),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2886,Z7321,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z221 65),Z4306,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z5372 u96 96),Z1307,Z1307⟩,⟨(R u45 Z2331 45),Z6132,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7722 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4494 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1427 12),Z5504,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u49 Z2589 49),(R Z6485 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3351⟩,⟨⟨Z979,(R Z4691 u107 107),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5638 u107 107) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2777,Z6807,Z2777,Z2777⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3991 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R Z4872 u72 72),Z1142,Z1142⟩,⟨Z2045,(R (R Z5853 u107 107) u112 112),Z2045,Z2045⟩,⟨Z2946,(R (R Z7511 u24 24) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z282 78),Z4354,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1342,(R Z5411 u112 112),Z1342,Z1342⟩,⟨(R u49 Z2502 49),Z6212,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7810,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4530 u96 96) u107 107),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1483 29),Z5528,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2647,Z6536,Z2647,Z2647⟩,Z3433⟩,⟨⟨Z1004,Z4715,Z1004,Z1004⟩,⟨Z1789,(R Z5662 u96 96),Z1789,Z1789⟩,⟨Z2802,Z6839,Z2802,Z2802⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4016 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R Z5316 u96 96),Z1181,Z1181⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5968,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z7634 u24 24),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4414,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1374,(R Z5438 u112 112),Z1374,Z1374⟩,⟨(R u113 Z2520 113),(R Z6289 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3211⟩,⟨⟨Z901,(R Z4551 u96 96),Z901,Z901⟩,⟨(R u29 Z1505 29),Z5557,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2714 113),Z6609,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3527⟩,⟨⟨Z1029,(R Z4797 u72 72),Z1029,Z1029⟩,⟨(R Z1844 u44 44),(R Z5701 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u103 Z2830 103),(R Z6947 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3845,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1077 93),(R Z4825 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,(R (R Z5745 u96 96) u112 112),Z1948,Z1948⟩,⟨Z2873,(R (R Z7117 u24 24) u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z161 12),(R Z4272 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z5353 u100 100),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u45 Z2301 45),Z6060,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3034 124),(R (R Z7677 u24 24) u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4466,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1409,(R (R Z5468 u100 100) u112 112),Z1409,Z1409⟩,⟨(R u113 Z2556 113),(R Z6448 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3318⟩,⟨⟨Z941,Z4607,Z941,Z941⟩,⟨(R u93 Z1594 93),(R (R Z5603 u96 96) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2762,(R Z6719 u24 24),Z2762,Z2762⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,(R (R Z4850 u72 72) u96 96),Z1124,Z1124⟩,⟨(R u103 Z2016 103),(R Z5785 u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2890,(R (R Z7342 u24 24) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z244 u77 77),Z4312,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1316,(R Z5378 u100 100),Z1316,Z1316⟩,⟨(R u45 Z2385 45),Z6160,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7731 u64 64),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4507,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u124 Z1448 124),(R Z5510 u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2603 113),Z6496,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3370⟩,⟨⟨Z984,(R Z4695 u112 112),Z984,Z984⟩,⟨Z1712,(R Z5643 u112 112),Z1712,Z1712⟩,⟨Z2781,(R Z6819 u24 24),Z2781,Z2781⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3997 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R (R Z4890 u72 72) u107 107),Z1146,Z1146⟩,⟨Z2049,(R Z5859 u107 107),Z2049,Z2049⟩,⟨(R Z2968 u60 60),(R Z7560 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z4368,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1348,Z5418,Z1348,Z1348⟩,⟨(R u113 Z2508 113),(R Z6232 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3175,Z7844,Z3175,Z3175⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4534 u96 96) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1488 93),(R Z5533 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2652 u60 60),Z6556,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3489⟩,⟨⟨(R Z1014 u24 24),Z4719,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1819,(R Z5671 u100 100),Z1819,Z1819⟩,⟨Z2815,Z6848,Z2815,Z2815⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4031 u72 72) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,(R Z5322 u112 112),Z1191,Z1191⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5984 u24 24),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z2992 106),(R Z7639 u24 24),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z366,Z4422,Z366,Z366⟩,⟨Z1382,(R Z5443 u96 96),Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R Z6356 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3233 u64 64)⟩,⟨⟨Z920,(R (R Z4568 u100 100) u107 107),Z920,Z920⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5575 u107 107),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2736,Z6624,Z2736,Z2736⟩,Z3534⟩,⟨⟨Z1033,(R Z4801 u72 72),Z1033,Z1033⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5708 u96 96) u100 100),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2835,(R Z6974 u24 24),Z2835,Z2835⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3852,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R (R Z4833 u72 72) u112 112),Z1091,Z1091⟩,⟨Z1962,(R Z5752 u96 96),Z1962,Z1962⟩,⟨Z2877,(R Z7227 u24 24),Z2877,Z2877⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4277,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u29 Z1261 29),Z5361,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3079 124),(R (R Z7684 u24 24) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z512,(R Z4470 u96 96),Z512,Z512⟩,⟨Z1413,Z5480,Z1413,Z1413⟩,⟨Z2575,(R Z6456 u24 24),Z2575,Z2575⟩,Z3326⟩,⟨⟨Z959,Z4618,Z959,Z959⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5612 u100 100) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2769,Z6737,Z2769,Z2769⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,(R (R Z4857 u72 72) u96 96),Z1132,Z1132⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5805 u107 107),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u49 Z2908 49),(R Z7387 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z259,(R Z4326 u96 96),Z259,Z259⟩,⟨Z1323,Z5386,Z1323,Z1323⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6180,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u124 Z3096 124),(R Z7740 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4514 u96 96) u100 100),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1469 29),Z5517,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2613 113),Z6512,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3382⟩,⟨⟨Z989,(R Z4703 u112 112),Z989,Z989⟩,⟨(R Z1737 u42 42),Z5649,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2785,(R Z6827 u24 24),Z2785,Z2785⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4003 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,(R (R Z4896 u72 72) u112 112),Z1164,Z1164⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),(R Z5868 u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨(R u124 Z2976 124),(R Z7576 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4380 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1355,(R Z5426 u112 112),Z1355,Z1355⟩,⟨(R u113 Z2512 113),Z6256,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4539 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5540 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2665 124),Z6572,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3496⟩,⟨⟨Z1018,Z4732,Z1018,Z1018⟩,⟨Z1825,Z5678,Z1825,Z1825⟩,⟨(R u103 Z2819 103),(R Z6873 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4042 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1196,(R Z5330 u100 100),Z1196,Z1196⟩,⟨Z2205,Z6000,Z2205,Z2205⟩,⟨Z3015,(R Z7643 u24 24),Z3015,Z3015⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4431 u100 100),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1391,Z5450,Z1391,Z1391⟩,⟨(R u49 Z2528 49),Z6396,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3242⟩,⟨⟨Z924,(R Z4576 u100 100),Z924,Z924⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5580 u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2743,Z6660,Z2743,Z2743⟩,Z3540⟩,⟨⟨Z1038,(R Z4809 u72 72),Z1038,Z1038⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5715 u96 96) u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2846,Z6984,Z2846,Z2846⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R (R Z4838 u72 72) u96 96),Z1105,Z1105⟩,⟨(R Z1971 u110 110),(R Z5759 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2882,(R Z7247 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z195 1),(R Z4294 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R Z5367 u96 96) u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),(R Z6100 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3083 124),(R Z7696 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4476 u100 100),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1419 12),(R Z5498 u107 107),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2579 49),(R Z6476 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3333⟩,⟨⟨Z968,(R Z4679 u107 107),Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5620 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2773,(R Z6794 u24 24),Z2773,Z2773⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3939,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1137,(R (R Z4864 u72 72) u100 100),Z1137,Z1137⟩,⟨Z2030,(R Z5810 u112 112),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z7500 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4347 u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1330,(R Z5406 u107 107),Z1330,Z1330⟩,⟨(R u49 Z2490 49),Z6192,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3105,Z7761,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4518 u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1475 29),(R Z5522 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2617 113),Z6524,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3395⟩,⟨⟨Z997,(R Z4707 u112 112),Z997,Z997⟩,⟨(R Z1761 u100 100),(R (R Z5657 u96 96) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2791,Z6831,Z2791,Z2791⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4008 u72 72) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1172 u24 24),(R Z4903 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5950 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u124 (R u106 Z2984 106) 124),Z7625,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4402 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,Z5431,Z1359,Z1359⟩,⟨(R u113 Z2516 113),Z6276,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3206⟩,⟨⟨Z883,(R Z4547 u96 96),Z883,Z883⟩,⟨Z1500,(R Z5549 u100 100),Z1500,Z1500⟩,⟨Z2681,Z6592,Z2681,Z2681⟩,Z3503⟩,⟨⟨Z1022,(R (R Z4788 u72 72) u96 96),Z1022,Z1022⟩,⟨Z1834,(R Z5696 u107 107),Z1834,Z1834⟩,⟨(R u103 Z2823 103),(R Z6883 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4047 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,(R Z5342 u100 100),Z1200,Z1200⟩,⟨(R Z2212 u44 44),Z6020,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3019,(R Z7652 u24 24),Z3019,Z3019⟩⟩,⟨⟨(R u65 Z446 65),(R Z4449 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R Z5455 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2532 49),Z6412,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3261 u111 111)⟩,⟨⟨Z928,(R Z4588 u100 100),Z928,Z928⟩,⟨(R u29 Z1557 29),(R Z5587 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2748,Z6676,Z2748,Z2748⟩,Z3575⟩,⟨⟨Z1042,(R Z4814 u72 72),Z1042,Z1042⟩,⟨Z1936,(R Z5721 u96 96),Z1936,Z1936⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7026 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1057 29),(R (R Z4821 u72 72) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1945,(R (R Z5741 u96 96) u107 107),Z1945,Z1945⟩,⟨Z2870,(R Z7110 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R u12 Z158 12),Z4262,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5350,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u45 Z2298 45),Z6052,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3029 124),(R (R Z7666 u24 24) u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z462 12),Z4455,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1406,(R Z5463 u96 96),Z1406,Z1406⟩,⟨(R u113 Z2553 113),Z6436,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u124 Z3301 124)⟩,⟨⟨Z933,(R Z4603 u112 112),Z933,Z933⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5597,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2754,(R Z6700 u64 64),Z2754,Z2754⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),(R Z4847 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2009 103),(R (R Z5781 u100 100) u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2887,Z7323,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z226 65),Z4308,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1309,(R Z5373 u100 100),Z1309,Z1309⟩,⟨(R u45 Z2332 45),Z6140,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3089 124),Z7725,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4495 u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1430 12),Z5505,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u49 Z2590 49),(R Z6488 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3352⟩,⟨⟨Z980,(R Z4692 u107 107),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5639 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2778,Z6809,Z2778,Z2778⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3992 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R Z4874 u72 72),Z1143,Z1143⟩,⟨Z2046,(R (R Z5855 u107 107) u112 112),Z2046,Z2046⟩,⟨Z2953,Z7516,Z2953,Z2953⟩⟩,⟨⟨(R u78 Z290 78),Z4362,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1343,Z5413,Z1343,Z1343⟩,⟨(R u49 Z2505 49),Z6216,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7811 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4531 u96 96) u107 107),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1484 93),Z5530,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2649 u60 60),Z6540,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3434⟩,⟨⟨Z1005,Z4716,Z1005,Z1005⟩,⟨(R Z1791 u39 39),(R (R Z5667 u100 100) u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2805,Z6840,Z2805,Z2805⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4027 u72 72) u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1184,(R Z5317 u100 100),Z1184,Z1184⟩,⟨(R u106 Z2170 106),Z5976,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2989 106),(R Z7635 u24 24),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z354,Z4416,Z354,Z354⟩,⟨Z1375,Z5439,Z1375,Z1375⟩,⟨(R u113 Z2521 113),(R Z6292 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3228⟩,⟨⟨Z905,(R Z4552 u96 96),Z905,Z905⟩,⟨(R u29 Z1507 29),Z5558,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2720 113),Z6612,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3528⟩,⟨⟨Z1030,(R Z4798 u72 72),Z1030,Z1030⟩,⟨Z1871,Z5703,Z1871,Z1871⟩,⟨Z2831,(R Z6959 u24 24),Z2831,Z2831⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z4826 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,(R (R Z5746 u96 96) u112 112),Z1950,Z1950⟩,⟨Z2874,Z7120,Z2874,Z2874⟩⟩,⟨⟨Z164,(R Z4273 u100 100),Z164,Z164⟩,⟨Z1254,Z5354,Z1254,Z1254⟩,⟨(R u45 Z2303 45),Z6064,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3038,(R Z7678 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R u78 Z502 78),Z4467,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1410,(R Z5471 u100 100),Z1410,Z1410⟩,⟨(R u113 Z2557 113),(R Z6449 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3319⟩,⟨⟨Z953,Z4608,Z953,Z953⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5604 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2763,Z6720,Z2763,Z2763⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1125,(R (R (R Z4853 u72 72) u96 96) u107 107),Z1125,Z1125⟩,⟨(R u103 Z2019 103),(R Z5788 u100 100),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2892,(R Z7352 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z247,Z4319,Z247,Z247⟩,⟨Z1317,(R Z5380 u100 100),Z1317,Z1317⟩,⟨(R u45 Z2394 45),Z6164,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3093 124),(R Z7732 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4508,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u124 Z1454 124),Z5512,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2604 113),Z6500,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3373⟩,⟨⟨Z985,(R Z4696 u112 112),Z985,Z985⟩,⟨(R Z1733 u42 42),(R Z5645 u112 112),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2782,(R Z6820 u24 24),Z2782,Z2782⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3999 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R (R Z4892 u72 72) u107 107),Z1147,Z1147⟩,⟨Z2050,(R Z5862 u107 107),Z2050,Z2050⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z7567 u24 24),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z300,Z4374,Z300,Z300⟩,⟨Z1350,Z5419,Z1350,Z1350⟩,⟨(R u113 Z2509 113),Z6244,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3176,Z7846,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4535 u96 96) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),(R (R Z5536 u96 96) u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2653 u60 60),Z6560,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3491⟩,⟨⟨(R Z1015 u24 24),Z4720,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1821,(R Z5674 u107 107),Z1821,Z1821⟩,⟨(R u103 Z2816 103),Z6850,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4032 u72 72) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,Z5325,Z1192,Z1192⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5988,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2999,(R Z7640 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4423,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1383,Z5445,Z1383,Z1383⟩,⟨(R u49 Z2525 49),Z6360,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z921,(R (R Z4570 u100 100) u112 112),Z921,Z921⟩,⟨(R u93 Z1533 93),(R Z5576 u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2737,(R Z6628 u64 64),Z2737,Z2737⟩,Z3536⟩,⟨⟨Z1034,(R (R Z4802 u72 72) u96 96),Z1034,Z1034⟩,⟨(R u109 Z1905 109),(R (R (R Z5711 u96 96) u100 100) u107 107),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2840,(R Z6977 u24 24),Z2840,Z2840⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z4834 u72 72),Z1095,Z1095⟩,⟨Z1963,(R (R Z5755 u100 100) u107 107),Z1963,Z1963⟩,⟨Z2879,(R Z7235 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4278,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u93 Z1281 93),Z5362,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2308 45),Z6084,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3080 124),(R (R Z7686 u24 24) u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4471 u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1414,(R (R Z5494 u107 107) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2576 49),(R Z6460 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3327⟩,⟨⟨Z960,Z4620,Z960,Z960⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5613 u100 100),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2770,Z6766,Z2770,Z2770⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,(R (R Z4858 u72 72) u96 96),Z1133,Z1133⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5806 u107 107),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u113 Z2921 113),Z7390,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z260,(R Z4327 u96 96),Z260,Z260⟩,⟨Z1327,Z5388,Z1327,Z1327⟩,⟨(R (R Z2459 u16 16) u64 64),Z6184,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7742,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4515 u96 96) u100 100),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),Z5519,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2614 113),Z6513,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3385⟩,⟨⟨Z991,(R Z4704 u112 112),Z991,Z991⟩,⟨(R u106 Z1755 106),Z5652,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2786,(R (R Z6828 u24 24) u64 64),Z2786,Z2786⟩,Z3691⟩⟩,⟨⟨⟨Z87,(R Z4004 u72 72),Z87,Z87⟩,⟨Z1167,(R (R Z4897 u72 72) u112 112),Z1167,Z1167⟩,⟨Z2083,Z5871,Z2083,Z2083⟩,⟨(R u106 Z2978 106),(R (R Z7577 u24 24) u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4386,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1356,Z5427,Z1356,Z1356⟩,⟨(R u113 Z2513 113),Z6260,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4540 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1495 93),(R Z5541 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2669 124),Z6580,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3498⟩,⟨⟨Z1019,(R Z4785 u72 72),Z1019,Z1019⟩,⟨Z1828,Z5679,Z1828,Z1828⟩,⟨Z2820,Z6876,Z2820,Z2820⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4043 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1197,(R Z5334 u107 107),Z1197,Z1197⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨Z3016,(R Z7644 u24 24),Z3016,Z3016⟩⟩,⟨⟨(R u1 Z421 1),(R Z4432 u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1394,Z5452,Z1394,Z1394⟩,⟨(R u49 Z2529 49),(R Z6400 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3258 u111 111)⟩,⟨⟨Z925,(R Z4583 u100 100),Z925,Z925⟩,⟨Z1553,Z5582,Z1553,Z1553⟩,⟨Z2745,Z6664,Z2745,Z2745⟩,Z3564⟩,⟨⟨Z1039,(R Z4811 u72 72),Z1039,Z1039⟩,⟨Z1924,(R (R Z5716 u96 96) u100 100),Z1924,Z1924⟩,⟨Z2852,Z6987,Z2852,Z2852⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R Z4840 u72 72),Z1114,Z1114⟩,⟨(R Z1972 u110 110),(R (R (R Z5774 u100 100) u107 107) u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2883,(R Z7271 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z200 1),(R Z4296 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1293 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7704 u64 64),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4479,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u12 Z1421 12),(R Z5499 u112 112),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2586 49),(R Z6477 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3335⟩,⟨⟨Z969,(R Z4680 u107 107),Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5621,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2774,Z6795,Z2774,Z2774⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,(R (R Z4866 u72 72) u100 100),Z1138,Z1138⟩,⟨Z2041,Z5812,Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R Z7501 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z270,(R Z4350 u112 112),Z270,Z270⟩,⟨Z1335,(R Z5407 u107 107),Z1335,Z1335⟩,⟨(R u49 Z2495 49),Z6196,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7770,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4519 u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1476 29),Z5523,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2626,Z6528,Z2626,Z2626⟩,Z3397⟩,⟨⟨Z998,(R Z4708 u112 112),Z998,Z998⟩,⟨Z1765,(R (R Z5658 u96 96) u112 112),Z1765,Z1765⟩,⟨Z2792,Z6833,Z2792,Z2792⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4012 u72 72) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1175,Z5313,Z1175,Z1175⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5956,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u124 Z2985 124),(R Z7626 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4403 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1360,(R Z5432 u96 96),Z1360,Z1360⟩,⟨(R u113 Z2517 113),Z6280,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3207 u110 110)⟩,⟨⟨Z894,(R Z4548 u96 96),Z894,Z894⟩,⟨(R u29 Z1501 29),(R Z5553 u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2682 49),Z6596,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3505⟩,⟨⟨Z1026,(R Z4790 u72 72),Z1026,Z1026⟩,⟨Z1837,(R Z5697 u107 107),Z1837,Z1837⟩,⟨(R u103 Z2827 103),(R Z6889 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4048 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1228,Z5343,Z1228,Z1228⟩,⟨(R Z2213 u44 44),Z6024,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3020 u60 60),(R Z7654 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4450 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5458 u96 96) u107 107),Z1401,Z1401⟩,⟨(R u113 Z2549 113),Z6416,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3263 u111 111)⟩,⟨⟨Z929,(R Z4597 u107 107),Z929,Z929⟩,⟨(R u29 Z1564 29),Z5589,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2749,Z6680,Z2749,Z2749⟩,Z3578⟩,⟨⟨(R u29 Z1044 29),(R (R Z4815 u72 72) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,(R Z5723 u96 96),Z1937,Z1937⟩,⟨(R (R Z2866 u24 24) u64 64),Z7029,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3842,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1070 93),(R Z4822 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R (R Z5742 u96 96) u107 107),Z1946,Z1946⟩,⟨Z2871,(R Z7113 u24 24),Z2871,Z2871⟩⟩,⟨⟨(R u12 Z159 12),Z4266,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5351,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u45 Z2299 45),(R Z6056 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3030 124),(R Z7673 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u78 Z491 78),Z4456,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1407,(R Z5464 u100 100),Z1407,Z1407⟩,⟨(R u113 Z2554 113),Z6440,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z934,(R Z4604 u112 112),Z934,Z934⟩,⟨(R u93 Z1592 93),(R Z5599 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2756,(R Z6708 u64 64),Z2756,Z2756⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1121 u24 24),(R Z4848 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2010 103),(R (R Z5782 u100 100) u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2888,(R Z7331 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z232 65),Z4309,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1311,(R (R Z5376 u100 100) u107 107),Z1311,Z1311⟩,⟨(R u45 Z2337 45),Z6148,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7726 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4498,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1441,Z5508,Z1441,Z1441⟩,⟨(R u49 Z2591 49),(R (R Z6489 u24 24) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3357⟩,⟨⟨Z981,(R Z4693 u112 112),Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5641 u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2779,(R Z6817 u64 64),Z2779,Z2779⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3994 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R Z4875 u72 72),Z1144,Z1144⟩,⟨Z2047,(R (R Z5856 u107 107) u112 112),Z2047,Z2047⟩,⟨Z2964,(R Z7521 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u78 Z291 78),Z4364,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1344,Z5414,Z1344,Z1344⟩,⟨(R u113 Z2506 113),Z6220,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7835,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4532 u96 96) u107 107),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1485 93),Z5531,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2650 u60 60),Z6548,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3437⟩,⟨⟨Z1009,Z4717,Z1009,Z1009⟩,⟨(R u103 Z1810 103),(R Z5668 u100 100),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2810 u39 39),Z6842,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4029 u72 72) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,Z5318,Z1187,Z1187⟩,⟨(R u106 Z2171 106),Z5980,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2990,(R Z7637 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z357,Z4418,Z357,Z357⟩,⟨Z1380,Z5441,Z1380,Z1380⟩,⟨Z2522,Z6352,Z2522,Z2522⟩,Z3229⟩,⟨⟨Z906,(R Z4556 u100 100),Z906,Z906⟩,⟨(R u29 Z1509 29),(R (R Z5572 u107 107) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2731,Z6616,Z2731,Z2731⟩,Z3531⟩,⟨⟨Z1031,(R Z4799 u72 72),Z1031,Z1031⟩,⟨(R u45 Z1879 45),Z5704,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u103 Z2832 103),(R Z6970 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R (R Z4827 u72 72) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,(R Z5748 u96 96),Z1951,Z1951⟩,⟨Z2875,(R Z7127 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4275 u100 100),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),(R Z5358 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2304 45),Z6068,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3043,(R Z7680 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4468,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1411,(R Z5475 u107 107),Z1411,Z1411⟩,⟨(R u113 Z2558 113),(R Z6451 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3320⟩,⟨⟨Z954,Z4614,Z954,Z954⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5606 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2764,(R Z6730 u64 64),Z2764,Z2764⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1127,Z1127⟩,⟨(R u103 Z2022 103),(R (R Z5802 u107 107) u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2895 49),(R Z7369 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z250,Z4322,Z250,Z250⟩,⟨Z1321,(R Z5381 u100 100),Z1321,Z1321⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6168 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7733,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4510,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5515 u107 107),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u113 Z2605 113),Z6504,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3375⟩,⟨⟨Z986,(R Z4701 u112 112),Z986,Z986⟩,⟨Z1735,(R Z5646 u112 112),Z1735,Z1735⟩,⟨Z2783,(R Z6821 u24 24),Z2783,Z2783⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4000 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R (R Z4893 u72 72) u107 107),Z1148,Z1148⟩,⟨(R Z2053 u39 39),(R Z5864 u112 112),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u124 Z2973 124),(R Z7572 u24 24),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z303,(R Z4378 u96 96),Z303,Z303⟩,⟨Z1353,(R Z5420 u96 96),Z1353,Z1353⟩,⟨(R u113 Z2510 113),(R Z6248 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3179 u64 64),(R Z7848 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4536 u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1490 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2654 u60 60),Z6564,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3493⟩,⟨⟨Z1016,Z4730,Z1016,Z1016⟩,⟨Z1822,(R Z5675 u112 112),Z1822,Z1822⟩,⟨Z2817,(R Z6855 u64 64),Z2817,Z2817⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4034 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z5326,Z1193,Z1193⟩,⟨(R u106 Z2182 106),Z5992,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3011,(R Z7641 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4425 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1388,(R Z5448 u107 107),Z1388,Z1388⟩,⟨(R u49 Z2526 49),Z6380,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z922,(R (R Z4571 u100 100) u112 112),Z922,Z922⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5577 u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2738,Z6653,Z2738,Z2738⟩,Z3538⟩,⟨⟨Z1036,(R (R Z4807 u72 72) u107 107),Z1036,Z1036⟩,⟨(R u109 Z1906 109),(R (R (R Z5712 u96 96) u100 100) u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2841,(R Z6978 u24 24),Z2841,Z2841⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3855,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R Z4836 u72 72),Z1101,Z1101⟩,⟨Z1966,(R (R Z5756 u100 100) u112 112),Z1966,Z1966⟩,⟨Z2880,(R (R Z7237 u24 24) u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z4280,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u93 Z1286 93),(R (R Z5363 u96 96) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2310 45),Z6096,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7687 u24 24) u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4472 u96 96),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u12 Z1416 12),(R Z5495 u107 107),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2577 49),(R Z6464 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3328⟩,⟨⟨Z962,(R (R Z4674 u107 107) u112 112),Z962,Z962⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5615 u100 100),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2771,Z6770,Z2771,Z2771⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,(R (R Z4859 u72 72) u100 100),Z1134,Z1134⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5807 u112 112),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u113 Z2927 113),(R Z7394 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z263,(R Z4328 u96 96),Z263,Z263⟩,⟨Z1328,Z5389,Z1328,Z1328⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6188 u24 24),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7747 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4516 u96 96) u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),Z5520,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2615 113),Z6516,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3390⟩,⟨⟨Z992,(R Z4705 u112 112),Z992,Z992⟩,⟨(R u106 Z1756 106),(R (R Z5653 u96 96) u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2787,Z6829,Z2787,Z2787⟩,Z3697⟩⟩,⟨⟨⟨Z88,(R (R Z4006 u72 72) u96 96),Z88,Z88⟩,⟨(R Z1169 u24 24),(R Z4899 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2095 45),Z5874,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2979,(R Z7587 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z340 79),Z4388,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1357,Z5429,Z1357,Z1357⟩,⟨(R u113 Z2514 113),Z6264,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3195⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4545 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),(R (R Z5545 u100 100) u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2672 124),Z6584,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3500⟩,⟨⟨Z1020,(R Z4786 u72 72),Z1020,Z1020⟩,⟨Z1830,(R (R Z5693 u107 107) u112 112),Z1830,Z1830⟩,⟨(R u103 Z2821 103),(R Z6877 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4044 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,(R Z5335 u112 112),Z1198,Z1198⟩,⟨(R Z2210 u44 44),Z6012,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3017,(R Z7646 u24 24),Z3017,Z3017⟩⟩,⟨⟨(R u65 Z434 65),Z4433,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5453,Z1395,Z1395⟩,⟨(R u49 Z2530 49),(R Z6404 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3259⟩,⟨⟨Z926,(R Z4584 u100 100),Z926,Z926⟩,⟨(R u29 Z1554 29),Z5583,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2746,Z6668,Z2746,Z2746⟩,Z3572⟩,⟨⟨Z1040,(R Z4812 u72 72),Z1040,Z1040⟩,⟨Z1925,(R (R Z5719 u96 96) u107 107),Z1925,Z1925⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6991 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1116 u24 24),(R (R Z4843 u72 72) u107 107),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1974 u110 110),(R (R Z5775 u100 100) u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2884,Z7285,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z206 1),Z4298,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1299 93),(R Z5369 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2325 109),(R Z6124 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3085 124),Z7707,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4492 u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1424,(R Z5501 u112 112),Z1424,Z1424⟩,⟨(R u49 Z2587 49),(R Z6480 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3337⟩,⟨⟨Z970,(R Z4687 u107 107),Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5623,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2775,(R Z6805 u64 64),Z2775,Z2775⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,(R (R Z4870 u72 72) u107 107),Z1139,Z1139⟩,⟨Z2043,Z5813,Z2043,Z2043⟩,⟨(R u113 Z2939 113),(R Z7506 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4351 u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1336,(R Z5408 u112 112),Z1336,Z1336⟩,⟨(R u49 Z2496 49),Z6200,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7786 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4520 u96 96),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1477 29),(R Z5526 u107 107),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2628,(R Z6529 u64 64),Z2628,Z2628⟩,Z3399⟩,⟨⟨Z999,Z4713,Z999,Z999⟩,⟨(R Z1786 u39 39),(R Z5659 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2794,Z6834,Z2794,Z2794⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4014 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1179,Z5314,Z1179,Z1179⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5960,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z7629 u64 64),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4404 u112 112),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1368,Z5434,Z1368,Z1368⟩,⟨(R u113 Z2518 113),Z6284,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3208 u110 110)⟩,⟨⟨Z896,(R Z4549 u96 96),Z896,Z896⟩,⟨(R u29 Z1502 29),(R Z5554 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2708 113),(R Z6600 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3506⟩,⟨⟨Z1027,(R (R Z4794 u72 72) u112 112),Z1027,Z1027⟩,⟨(R Z1840 u44 44),(R Z5698 u112 112),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2828,Z6890,Z2828,Z2828⟩,Z3774⟩⟩,⟨⟨⟨Z141,Z4253,Z141,Z141⟩,⟨Z1231,(R Z5346 u107 107),Z1231,Z1231⟩,⟨(R Z2214 u44 44),(R Z6028 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3021 u60 60),(R Z7661 u24 24),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4451 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,(R (R Z5459 u96 96) u112 112),Z1402,Z1402⟩,⟨(R u113 Z2550 113),Z6420,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u124 Z3291 124)⟩,⟨⟨Z930,(R Z4599 u107 107),Z930,Z930⟩,⟨(R u29 Z1566 29),(R Z5593 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2750,Z6684,Z2750,Z2750⟩,Z3589⟩,⟨⟨(R u29 Z1050 29),(R (R Z4816 u72 72) u100 100),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1938,(R Z5724 u96 96),Z1938,Z1938⟩,⟨Z2867,(R Z7083 u24 24),Z2867,Z2867⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3843,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),(R Z4824 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,(R (R Z5743 u96 96) u112 112),Z1947,Z1947⟩,⟨Z2872,(R Z7114 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z160,(R Z4270 u96 96),Z160,Z160⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z5352 u96 96),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u45 Z2300 45),Z6057,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3032 124),(R Z7674 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4463,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1408,(R (R Z5467 u100 100) u107 107),Z1408,Z1408⟩,⟨(R u113 Z2555 113),Z6444,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3317⟩,⟨⟨Z936,Z4606,Z936,Z936⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5602 u96 96) u107 107),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2757,(R Z6712 u64 64),Z2757,Z2757⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,(R (R (R Z4849 u72 72) u96 96) u100 100),Z1122,Z1122⟩,⟨(R u103 Z2013 103),(R Z5784 u100 100),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2889,(R Z7332 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z239 65),Z4310,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,(R (R Z5377 u100 100) u112 112),Z1315,Z1315⟩,⟨(R u45 Z2383 45),Z6152,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3091 124),(R Z7729 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4506,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u124 Z1443 124),Z5509,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2602 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3359⟩,⟨⟨Z983,(R Z4694 u112 112),Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5642 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2780,(R Z6818 u24 24),Z2780,Z2780⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3996 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R (R (R Z4889 u72 72) u107 107) u112 112),Z1145,Z1145⟩,⟨Z2048,(R Z5858 u107 107),Z2048,Z2048⟩,⟨(R (R Z2967 u42 42) u60 60),Z7559,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u78 Z293 78),Z4366,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1347,Z5417,Z1347,Z1347⟩,⟨(R u113 Z2507 113),Z6224,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3158,(R Z7836 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z830,(R (R Z4533 u96 96) u112 112),Z830,Z830⟩,⟨(R u93 Z1486 93),(R (R Z5532 u96 96) u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2651,Z6552,Z2651,Z2651⟩,Z3488⟩,⟨⟨(R Z1010 u24 24),Z4718,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5670 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2813 u39 39),(R Z6847 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4030 u72 72) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,(R Z5321 u107 107),Z1190,Z1190⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5981 u24 24),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z2991 106),(R Z7638 u24 24),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z360,Z4420,Z360,Z360⟩,⟨Z1381,Z5442,Z1381,Z1381⟩,⟨(R u49 Z2523 49),(R Z6353 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z907,(R (R Z4567 u100 100) u107 107),Z907,Z907⟩,⟨(R u93 Z1531 93),(R Z5573 u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2734,Z6620,Z2734,Z2734⟩,Z3533⟩,⟨⟨Z1032,(R Z4800 u72 72),Z1032,Z1032⟩,⟨(R u45 Z1880 45),Z5707,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2833 103),(R Z6971 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),(R Z4829 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1957,(R Z5749 u96 96),Z1957,Z1957⟩,⟨Z2876,Z7165,Z2876,Z2876⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4276 u100 100),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u29 Z1260 29),Z5359,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2305 45),Z6072,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3051 u107 107),(R (R Z7681 u24 24) u64 64),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4469 u96 96),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1412,(R Z5476 u112 112),Z1412,Z1412⟩,⟨Z2574,(R Z6452 u24 24),Z2574,Z2574⟩,Z3325⟩,⟨⟨Z958,Z4616,Z958,Z958⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5607 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2768,(R Z6736 u24 24),Z2768,Z2768⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R (R Z4855 u72 72) u96 96),Z1128,Z1128⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5803 u107 107),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u49 Z2902 49),(R Z7376 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z251,(R Z4325 u96 96),Z251,Z251⟩,⟨Z1322,(R Z5385 u112 112),Z1322,Z1322⟩,⟨(R (R Z2457 u16 16) u44 44),Z6172,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7735,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4511,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1468 29),(R Z5516 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2612 113),Z6509,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3378⟩,⟨⟨Z988,(R Z4702 u112 112),Z988,Z988⟩,⟨(R Z1736 u42 42),Z5648,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2784,(R Z6823 u24 24),Z2784,Z2784⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4002 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R (R Z4894 u72 72) u112 112),Z1161,Z1161⟩,⟨(R u103 Z2059 103),(R Z5865 u112 112),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z7575 u24 24),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z306,(R Z4379 u96 96),Z306,Z306⟩,⟨Z1354,(R Z5425 u107 107),Z1354,Z1354⟩,⟨(R u113 Z2511 113),Z6252,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3180 u64 64),(R Z7851 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4538 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5538 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2663 124),(R Z6568 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3495⟩,⟨⟨Z1017,Z4731,Z1017,Z1017⟩,⟨Z1824,Z5676,Z1824,Z1824⟩,⟨Z2818,Z6857,Z2818,Z2818⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4036 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1195,Z5328,Z1195,Z1195⟩,⟨(R (R u106 Z2187 106) u110 110),Z5996,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3012,(R (R Z7642 u24 24) u64 64),Z3012,Z3012⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4426 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1389,(R Z5449 u112 112),Z1389,Z1389⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3237⟩,⟨⟨Z923,(R (R Z4572 u100 100) u112 112),Z923,Z923⟩,⟨(R u93 Z1535 93),(R Z5579 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2742,Z6656,Z2742,Z2742⟩,Z3539⟩,⟨⟨Z1037,(R (R Z4808 u72 72) u112 112),Z1037,Z1037⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5713 u96 96) u100 100),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2843,(R (R Z6981 u24 24) u64 64),Z2843,Z2843⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3857,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z4837 u72 72),Z1102,Z1102⟩,⟨Z1969,(R Z5757 u100 100),Z1969,Z1969⟩,⟨Z2881,Z7243,Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4293 u112 112),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u93 Z1287 93),(R Z5364 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2312 45),(R Z6097 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3082 124),Z7688,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4475 u100 100),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1418,(R Z5497 u107 107),Z1418,Z1418⟩,⟨(R u49 Z2578 49),(R Z6472 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3331⟩,⟨⟨Z967,(R (R Z4675 u107 107) u112 112),Z967,Z967⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5619 u107 107),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2772,Z6777,Z2772,Z2772⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1135,(R (R (R Z4863 u72 72) u100 100) u112 112),Z1135,Z1135⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5809 u112 112),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u113 Z2928 113),(R Z7489 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4330 u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1329,(R (R Z5403 u107 107) u112 112),Z1329,Z1329⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6189,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u124 Z3100 124),(R Z7758 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4517 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1474 29),(R Z5521 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2616 113),Z6520,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3394⟩,⟨⟨Z993,(R Z4706 u112 112),Z993,Z993⟩,⟨(R u106 Z1758 106),(R Z5654 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2789,Z6830,Z2789,Z2789⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4007 u72 72) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1170 u24 24),(R Z4900 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2107 u42 42),Z5930,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 Z2983 124),(R Z7611 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4399 u107 107),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1358,Z5430,Z1358,Z1358⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4546 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5546 u100 100) u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2677 u100 100),Z6588,(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3501⟩,⟨⟨Z1021,(R Z4787 u72 72),Z1021,Z1021⟩,⟨Z1831,(R Z5694 u107 107),Z1831,Z1831⟩,⟨Z2822,(R Z6880 u64 64),Z2822,Z2822⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4046 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1199,Z5340,Z1199,Z1199⟩,⟨(R Z2211 u44 44),Z6016,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,(R (R Z7651 u24 24) u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4435,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,(R (R Z5454 u96 96) u100 100),Z1396,Z1396⟩,⟨(R u49 Z2531 49),Z6408,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3260 u111 111)⟩,⟨⟨Z927,(R Z4586 u100 100),Z927,Z927⟩,⟨(R u29 Z1555 29),Z5586,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2747,(R Z6672 u64 64),Z2747,Z2747⟩,Z3574⟩,⟨⟨Z1041,(R Z4813 u72 72),Z1041,Z1041⟩,⟨Z1935,(R (R Z5720 u96 96) u112 112),Z1935,Z1935⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7015 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1117 u24 24),(R (R Z4844 u72 72) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1975 u110 110),(R (R Z5778 u100 100) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2885,(R Z7319 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z218,Z4305,Z218,Z218⟩,⟨Z1304,(R Z5371 u96 96),Z1304,Z1304⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z6128,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7711 u64 64),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4493 u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u12 Z1425 12),(R Z5502 u112 112),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2588 49),(R Z6484 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3339⟩,⟨⟨Z971,(R Z4690 u107 107),Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5624,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2776,(R Z6806 u24 24),Z2776,Z2776⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R (R Z4871 u72 72) u112 112),Z1140,Z1140⟩,⟨Z2044,Z5816,Z2044,Z2044⟩,⟨Z2942,(R Z7508 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z281 78),(R Z4352 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1341,(R Z5410 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2500 49),Z6204,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7789,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4529 u96 96) u107 107),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1480 29),(R Z5527 u112 112),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2635,(R Z6532 u64 64),Z2635,Z2635⟩,Z3432⟩,⟨⟨Z1003,Z4714,Z1003,Z1003⟩,⟨(R Z1788 u39 39),(R Z5661 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2796,(R Z6838 u64 64),Z2796,Z2796⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4015 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,Z5315,Z1180,Z1180⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5964,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u124 Z2987 124),(R Z7633 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4406,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,(R Z5437 u107 107),Z1369,Z1369⟩,⟨(R u113 Z2519 113),Z6288,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3209 u110 110)⟩,⟨⟨Z900,(R Z4550 u96 96),Z900,Z900⟩,⟨(R u29 Z1504 29),Z5555,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2713 113),Z6608,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3512⟩,⟨⟨Z1028,(R Z4795 u72 72),Z1028,Z1028⟩,⟨(R Z1843 u44 44),(R Z5700 u112 112),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u103 Z2829 103),(R Z6931 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3793⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4254,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1234,(R Z5347 u112 112),Z1234,Z1234⟩,⟨Z2215,Z6032,Z2215,Z2215⟩,⟨(R Z3023 u60 60),(R Z7662 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4452 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1403,(R Z5460 u96 96),Z1403,Z1403⟩,⟨(R u113 Z2551 113),Z6428,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3292⟩,⟨⟨Z931,(R Z4601 u112 112),Z931,Z931⟩,⟨(R u29 Z1568 29),Z5594,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2751,(R Z6685 u64 64),Z2751,Z2751⟩,Z3591⟩,⟨⟨(R u29 Z1051 29),(R Z4817 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1940,(R (R (R Z5738 u96 96) u107 107) u112 112),Z1940,Z1940⟩,⟨Z2868,(R Z7095 u24 24),Z2868,Z2868⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33502 ok33502)
