import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s33689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 9002803822876323872788) (lf 57349)) (node (lf 12148056197) (lf 105560633008192) (lf 12148056197) (lf 12148056197)) (node (lf 106115624304816) (lf 9371954890327439704108) (lf 106115624304816) (lf 106115624304816)) (node (lf 8523604055) (lf 972862741730230294) (lf 8523604055) (lf 8523604055))) (node (node (lf 1006739467) (lf 3391803) (lf 1107986671322202144) (lf 1006739467)) (node (lf 130304007577765) (lf 864785696119324716) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 1130504673351368752) (lf 7986864231) (lf 7986864231))) (node (node (lf 936845489248256136) (lf 3359103) (lf 8707908152260916215888) (lf 936845489248256136)) (node (lf 64324987297813) (lf 8264852999531353325596) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 963882477960216652) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 1099005862830047336) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5973155873) (lf 963857187447791646) (lf 5973155873) (lf 5973155873)) (node (lf 1548459) (lf 8264952079822667284510) (lf 1548459) (lf 1548459)) (node (lf 729173) (lf 972862741059141644) (lf 729173) (lf 729173)) (node (lf 974905) (lf 8707754990291166740488) (lf 974905) (lf 974905)))) (node (node (node (lf 729663413244969092) (lf 3293455) (lf 891795194289324054) (lf 729663413244969092)) (node (lf 11879637157) (lf 1144026463994478659) (lf 11879637157) (lf 11879637157)) (node (lf 125358554316932) (lf 7527136368864564609070) (lf 125358554316932) (lf 125358554316932)) (node (lf 53332287299617) (lf 108862053597216) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112709673787531) (lf 3440973) (lf 1108019656671526944) (lf 112709673787531)) (node (lf 34637770711055) (lf 954862086713409588) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906513101) (lf 9298167919530025418806) (lf 15906513101) (lf 15906513101)) (node (lf 9076870068535266164902) (lf 1130538758212337712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 109962102702152) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 14832836821) (lf 1144031961552912470) (lf 14832836821) (lf 14832836821)) (node (lf 7583965233) (lf 5534653800828964536328) (lf 7583965233) (lf 7583965233))) (node (node (lf 85837127663781805736280084) (lf 918828892922937388) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575917) (lf 900806794409476126) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 738675560569667598) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 738667307118886924) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1351813) (lf 3178789) (lf 9002839852772854530070) (lf 1351813)) (node (lf 12416589961) (lf 1135030262339436640) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 747687708499165220) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 8707800041680603316260) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 105562780860480) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681615) (lf 8265096213702441074752) (lf 16040681615) (lf 16040681615)) (node (lf 68727060930661) (lf 1044943975603830854) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5838921751) (lf 774704902311346204) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 9371810766343270563868) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 747682759421771784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 7305586267904576503816) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572614550798350) (lf 1144009973803499566) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 6641611587432091074604) (lf 16980091053) (lf 16980091053)) (node (lf 1826971) (lf 1130537656418992142) (lf 1826971) (lf 1826971)) (node (lf 8523800687) (lf 9002677718788222386190) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 1071947978161569824) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 900805697045331996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 918833287546896436) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564517) (lf 891803996086911014) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222791) (lf 3342697) (lf 9003074054247129382960) (lf 11745222791)) (node (lf 106114751766673) (lf 1135023663994601556) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513271053890756680) (lf 954873079682203720) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1135037413930401964) (lf 1130534362313244752) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1543675913) (lf 1134996726765027356) (lf 1543675913) (lf 1543675913)) (node (lf 466997) (lf 9298122869240100470812) (lf 466997) (lf 466997)) (node (lf 9076798002144061571222) (lf 1130534357481406472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421687) (lf 7674593206973476683784) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6510092321) (lf 864791188510081078) (lf 6510092321) (lf 6510092321)) (node (lf 12819292335) (lf 9298023798844391161900) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1071941933398343700) (lf 6241755165) (lf 6241755165)) (node (lf 8523751489) (lf 972858889278324756) (lf 8523751489) (lf 8523751489))))) (node (node (node (node (lf 90119) (lf 3383707) (lf 7674737328758622568468) (lf 90119)) (node (lf 30239724199943) (lf 918844280247222339) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 7084360467899201519662) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 1062934734277804054) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3350935) (lf 1107994367903711264) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 94567664582700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 1130517867491098672) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 89620667826204) (lf 9076861052532334362712) (lf 12013707411)) (node (lf 134702322573461) (lf 6420241642551826022428) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 1144026463994773580) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 1130534364192292972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573028833030733832) (lf 1134996726899245086) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1564843) (lf 7527091324072197799966) (lf 1564843) (lf 1564843)) (node (lf 119311441764553) (lf 1062934733606715404) (lf 119311441764553) (lf 119311441764553)) (node (lf 958569) (lf 8781587002582412951560) (lf 958569) (lf 958569)))) (node (node (node (lf 2483101701) (lf 3522841) (lf 1062931982679539734) (lf 2483101701)) (node (lf 12416589991) (lf 116555749425219) (lf 12416589991) (lf 12416589991)) (node (lf 12027736542807803314182) (lf 9298023799943902789678) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709890961617) (lf 118753161642011) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95117487743109) (lf 3244369) (lf 7305703376888051138596) (lf 95117487743109)) (node (lf 97318524510351) (lf 1144013271063314484) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832738445) (lf 7527172407557188288576) (lf 14832738445) (lf 14832738445)) (node (lf 13282160193960349040712) (lf 1130522266074546232) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136348821) (lf 117657408553027) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 9297969746852769595420) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368533) (lf 1144052852273938544) (lf 14564368533) (lf 14564368533)) (node (lf 16443662515) (lf 8559919828922833928200) (lf 16443662515) (lf 16443662515))) (node (node (lf 846763051944411276) (lf 1008900880973979692) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107765) (lf 8265096195010743402526) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 1130504671069667342) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 1107962482066194444) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 8560226081394077073430) (lf 2617319431)) (node (lf 828759099600830600) (lf 138549404860528) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333810761) (lf 7379562419573154644020) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990887) (lf 891802896575283236) (lf 1990887) (lf 1990887))) (node (node (lf 1215988393071165446) (lf 3539291) (lf 9003074047650059616292) (lf 1215988393071165446)) (node (lf 11216124835161333678124) (lf 954873081829687368) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1071978771065159878) (lf 963875880890449984) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68726792233005) (lf 1071965573368102982) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 819744752848519196) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 9298059818845317169180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 828747552714588168) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980628) (lf 792708304429383688) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 999903581552459926) (lf 918833290969448500) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 7527082324569524437036) (lf 4362592303) (lf 4362592303)) (node (lf 2056395) (lf 738675560972320788) (lf 2056395) (lf 2056395)) (node (lf 1148555360443678910) (lf 6493992582353198022670) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13355901063) (lf 3309873) (lf 936845484885409824) (lf 13355901063)) (node (lf 59926403964965) (lf 85771571560476) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399305) (lf 9298113875234985246772) (lf 14027399305) (lf 14027399305)) (node (lf 15638241445) (lf 972868789379727398) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015053) (lf 3244399) (lf 8560181064089500958776) (lf 97316511015053)) (node (lf 3691421747) (lf 1135024763506229334) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 9298122893429356281928) (lf 14027432081) (lf 14027432081)) (node (lf 69826572574767) (lf 1044953871208480856) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972959255) (lf 774708756708950046) (lf 5972959255) (lf 5972959255)) (node (lf 12953526455) (lf 1134992876326748188) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 1130538755527983112) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 8707655911099364409352) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 1008906378532118582) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 8265042159511796252716) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 85222217744406) (lf 16980386013) (lf 16980386013)) (node (lf 1024065) (lf 1107966880112705556) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 8560226080294565445652) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1135017065582231619) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369674953) (lf 9297969756748374245422) (lf 15369674953) (lf 15369674953)) (node (lf 17114587351) (lf 1130538756467507222) (lf 17114587351) (lf 17114587351))) (node (node (lf 24740957888523) (lf 3547567) (lf 1044953867785797664) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 900815592649981998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249052440094493458444) (lf 9371846809433940754486) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638257863) (lf 1130531061630828592) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 94568939913260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 7527046286976412385308) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486623764) (lf 1008922872280514644) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129722695761) (lf 1108015261108060268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286299) (lf 783720896249823267) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 7527136360068471586846) (lf 1466523) (lf 1466523)) (node (lf 123159866687700) (lf 1098963530625744908) (lf 123159866687700) (lf 123159866687700)) (node (lf 7852597305) (lf 9003056017858387312648) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 7305658333195195957270) (lf 10000343173)) (node (lf 15637880999) (lf 1144030862041055299) (lf 15637880999) (lf 15637880999)) (node (lf 13490512007) (lf 918829989012013102) (lf 13490512007) (lf 13490512007)) (node (lf 123709958062288) (lf 138004279394336) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 112711552868493) (lf 3473749) (lf 8707655926492527198244) (lf 112711552868493)) (node (lf 131403384938639) (lf 100065222721590) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730827) (lf 900825486107148352) (lf 16040730827) (lf 16040730827)) (node (lf 109412288176133265261412394) (lf 1130534360702631992) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 954862087049461892) (lf 9664593987) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 9371765730346996776988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416725) (lf 698134917183275016) (lf 16443416725) (lf 16443416725)) (node (lf 2007157) (lf 6789068426640514777096) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 1135001672419401772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 8265105202209998159902) (lf 12953559221) (lf 12953559221)) (node (lf 1827037) (lf 1130517865209397262) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 9002749775282748817420) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 9076861016248450646038) (lf 4764852231)) (node (lf 1044936280432230536) (lf 1144052854756982908) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101532535098593321030) (lf 8265006135112823734324) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819))) (node (node (lf 9731956875) (lf 3440993) (lf 9076626837863919976486) (lf 9731956875)) (node (lf 11879702701) (lf 1135017066924834888) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065127054) (lf 9298167925027583557696) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104127639757) (lf 1107994370387132486) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145159) (lf 900805692213452828) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 9298077833243826683932) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1130512367248523272) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298262528114529304756) (lf 972852292208558088) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 35736342749213) (lf 963869282075697204) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341879) (lf 7084369473998944649260) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 1130504671472320532) (lf 6510321749) (lf 6510321749)) (node (lf 1040509) (lf 8559964871516177481748) (lf 1040509) (lf 1040509)))) (node (node (node (lf 4899020807) (lf 3506485) (lf 1071953475719790624) (lf 4899020807)) (node (lf 33538124849165) (lf 783713206245113886) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668971721) (lf 9298167918430513791028) (lf 128107668971721) (lf 128107668971721)) (node (lf 2007269) (lf 1062940781927301158) (lf 2007269) (lf 2007269))) (node (node (lf 97316510998665) (lf 3449251) (lf 7969930297422576746566) (lf 97316510998665)) (node (lf 12282388627) (lf 1144037460319125600) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 9371954905720602493000) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541540398) (lf 1071975468972752984) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 2214764553) (lf 819744752982736926) (lf 2214764553) (lf 2214764553)) (node (lf 499763) (lf 774706004842872862) (lf 499763) (lf 499763)) (node (lf 5973401685) (lf 85221546655756) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 7674674271766769500168) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29140078338053) (lf 900825483422752832) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362543153) (lf 918828889500385324) (lf 4362543153) (lf 4362543153)) (node (lf 14832803997) (lf 1130494776001740822) (lf 14832803997) (lf 14832803997)) (node (lf 925793) (lf 9002749779680795328532) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 9003074038853966594068) (lf 1335431)) (node (lf 15503646887) (lf 1008918473160097859) (lf 15503646887) (lf 15503646887)) (node (lf 125358554317000) (lf 819750797209681966) (lf 125358554317000) (lf 125358554317000)) (node (lf 17114587295) (lf 96767425511456) (lf 17114587295) (lf 17114587295))) (node (node (lf 9887797112474035109892) (lf 3342663) (lf 1108013059601661984) (lf 9887797112474035109892)) (node (lf 26941189316623) (lf 1135002773273673774) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 8265105215404137693238) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911015) (lf 1098975076504469552) (lf 16040911015) (lf 16040911015))) (node (node (lf 3557007381) (lf 100066498052150) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759956) (lf 9371720694350722990108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771155) (lf 1144030862041284692) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722499121) (lf 1108016360619688046) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1286173) (lf 810742495423397932) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 864777997390446622) (lf 2056347) (lf 2056347)) (node (lf 778333) (lf 698139315632504846) (lf 778333) (lf 778333)) (node (lf 729145) (lf 666609712812425228) (lf 729145) (lf 729145)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 7969786155846221561878) (lf 11074117765)) (node (lf 15637815461) (lf 1135024762163740739) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575462789254) (lf 9371954891426951331886) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 876647) (lf 135247849324571) (lf 876647) (lf 876647))) (node (node (lf 6346382602072256233604) (lf 3408215) (lf 7674674287159932289060) (lf 6346382602072256233604)) (node (lf 8781505959783715651726) (lf 918839886764146752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027382927) (lf 8265060184905422045248) (lf 14027382927) (lf 14027382927)) (node (lf 16040943819) (lf 1130517868967493702) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080563219) (lf 139647641436227) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091735) (lf 7896071240443822080028) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 698140414741495816) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 8559955857719852957704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 52229017165839) (lf 864786790463569966) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685058221) (lf 9298167906335885885470) (lf 12685058221) (lf 12685058221)) (node (lf 1810587) (lf 1062934733740933134) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 8560226075896518934540) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 9597689991) (lf 3506477) (lf 1098968476816801824) (lf 9597689991)) (node (lf 11745468587) (lf 783712106733486108) (lf 11745468587) (lf 11745468587)) (node (lf 13490512009) (lf 900818889037381684) (lf 13490512009) (lf 13490512009)) (node (lf 7852597349) (lf 1107975678689460260) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671497359) (lf 3178857) (lf 8707800048277673082928) (lf 10671497359)) (node (lf 11879702673) (lf 1135019265948090444) (lf 11879702673) (lf 11879702673)) (node (lf 62127843418185) (lf 9372081002112122585152) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 1044949473161969744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870385950048390) (lf 1008895937198424092) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 954848890426392604) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 1044920334828765192) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800631) (lf 6493992579054663139336) (lf 8523800631) (lf 8523800631))) (node (node (lf 53330676293663) (lf 98963563241524) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575607) (lf 9371765739143089799212) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1044920335634071572) (lf 6241820749) (lf 6241820749)) (node (lf 1040497) (lf 747678904554356756) (lf 1040497) (lf 1040497)))) (node (node (node (lf 13490004103) (lf 3424567) (lf 936849882931986464) (lf 13490004103)) (node (lf 90673421238059478307651596) (lf 1008893187614048286) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769480) (lf 9372080995515052818484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 1130537658029604902) (lf 7449944167) (lf 7449944167))) (node (node (lf 792713258540826760) (lf 3416479) (lf 9003056051943247773766) (lf 792713258540826760)) (node (lf 64324987412517) (lf 7084261378811794538524) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 7896161338824648720460) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 1062977065811017832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5972860937) (lf 900806791725080606) (lf 5972860937) (lf 5972860937)) (node (lf 417835) (lf 783713204097630238) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 828747552983023628) (lf 5973401673) (lf 5973401673)) (node (lf 7986913385) (lf 9002839845076273135624) (lf 7986913385) (lf 7986913385))) (node (node (lf 10773348923200854310916) (lf 963875879145463872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557171377) (lf 9371900847131911159852) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826911) (lf 1130504671606538262) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 7674638249566820237332) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 7969822183543728963604) (lf 90117)) (node (lf 15369412773) (lf 1135012670153392192) (lf 15369412773) (lf 15369412773)) (node (lf 106115624272048) (lf 1135001672419770412) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376054815) (lf 1130522263792844822) (lf 6376054815) (lf 6376054815))) (node (node (lf 9597722763) (lf 3440955) (lf 936857579513495584) (lf 9597722763)) (node (lf 130304007577741) (lf 900814493138354220) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925323) (lf 864791191529979958) (lf 1925323) (lf 1925323)) (node (lf 7449927751) (lf 891809493645049904) (lf 7449927751) (lf 7449927751))) (node (node (lf 936845489248239752) (lf 3383707) (lf 9003056057440805912656) (lf 936845489248239752)) (node (lf 93089501971846011145191444) (lf 711654510547943452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 1008918474234003532) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 1108013062084804712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5973155849) (lf 1008895937332641822) (lf 5973155849) (lf 5973155849)) (node (lf 1548443) (lf 810734801861902366) (lf 1548443) (lf 1548443)) (node (lf 794713) (lf 1130522263121756172) (lf 794713) (lf 794713)) (node (lf 7986815065) (lf 7969930263337716285448) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1089541) (lf 3375385) (lf 936831191234117654) (lf 1089541)) (node (lf 12416508069) (lf 963886874261880899) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 7896071250339426730030) (lf 1630279) (lf 1630279)) (node (lf 6510223393) (lf 108859906113568) (lf 6510223393) (lf 6510223393))) (node (node (lf 95118293049483) (lf 3457357) (lf 6494001601647080685604) (lf 95118293049483)) (node (lf 61026049777679) (lf 1008905282241953844) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432077) (lf 9371954895824997842998) (lf 14027432077) (lf 14027432077)) (node (lf 1908841) (lf 891813891691561016) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 109960827043907) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 7822230220953321111580) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007239381) (lf 1135030259722092640) (lf 134705007239381) (lf 134705007239381)) (node (lf 1990771) (lf 630578716770140168) (lf 1990771) (lf 1990771))) (node (node (lf 85837127663781805736280076) (lf 954857684640227372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 9298059819944828796958) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 747682759824424974) (lf 778315) (lf 778315)) (node (lf 1007723) (lf 792710503452639244) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1105927) (lf 3195173) (lf 9076626829067826954262) (lf 1105927)) (node (lf 15637881009) (lf 1135030259721961539) (lf 15637881009) (lf 15637881009)) (node (lf 57730333745223) (lf 819754095744565300) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 792723704772952100) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980976582788) (lf 3391835) (lf 8781587017975575740452) (lf 7527046286980976582788)) (node (lf 62125695688749) (lf 1135012668878323776) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966907023) (lf 954868681635692608) (lf 14966907023) (lf 14966907023)) (node (lf 68727060930637) (lf 1130531063107223622) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238650327059) (lf 783715955829489692) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418967) (lf 7822320292945868685340) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 1130494775062216712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664461493) (lf 8707538817509052563464) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 105014031999119) (lf 819754099167117364) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091037) (lf 7084333445201925619756) (lf 16980091037) (lf 16980091037)) (node (lf 1728715) (lf 1107970730014720014) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 9002686725987477143566) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 1107976775717404704) (lf 11208351879)) (node (lf 1417261) (lf 918820095554846748) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9298077846437966217268) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1130512369261789222) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745353871) (lf 3359083) (lf 9076861030542101807152) (lf 11745353871)) (node (lf 12953460881) (lf 1144030863249358932) (lf 12953460881) (lf 12953460881)) (node (lf 12396716473473078755400) (lf 9298113886230101524552) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298226494919463764140) (lf 1098992668690514000) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825393685) (lf 1134992876326379548) (lf 3825393685) (lf 3825393685)) (node (lf 532537) (lf 1008892085954936860) (lf 532537) (lf 532537)) (node (lf 9076770979996205891734) (lf 1098963530357309448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 6789194527430081380360) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 954863182198366262) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 7527172396562072010796) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1130534358286712852) (lf 8389369885) (lf 8389369885)) (node (lf 8523620417) (lf 1044916484389994516) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 8560181044298291658772) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 963880277192015939) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 7527082325669036064814) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 1071941933532561430) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624270987) (lf 3375425) (lf 1044949469739221024) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1135001673762045996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 8265042165009354391606) (lf 44535388921869) (lf 44535388921869)) (node (lf 6912794663) (lf 972874286937866288) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 85771571191836) (lf 9076861061328427384936) (lf 14161191059)) (node (lf 103916265447573) (lf 6641602571436743295004) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262711230546) (lf 9372081008709192351820) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7584210993) (lf 1099008061853302892) (lf 7584210993) (lf 7584210993))) (node (node (lf 1269787) (lf 1134993975838007326) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 8264961087021922041886) (lf 1564827) (lf 1564827)) (node (lf 123709622509769) (lf 1062926486128656396) (lf 123709622509769) (lf 123709622509769)) (node (lf 958553) (lf 8560262102494514708488) (lf 958553) (lf 958553)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 1107967979624333334) (lf 2483134469)) (node (lf 11879637129) (lf 1135023665269669972) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821732469624815622) (lf 9371810776238875213870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764496) (lf 118757658394656) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112709673787525) (lf 3375445) (lf 7674638258362913259556) (lf 112709673787525)) (node (lf 97318524477583) (lf 864791193677463606) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 7822320312737077985344) (lf 15906480269) (lf 15906480269)) (node (lf 15638257865) (lf 1130531062167699512) (lf 15638257865) (lf 15638257865))) (node (node (lf 810733704834072708) (lf 123156242235488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 9371756723147742019612) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 96767426125872) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 666607513789169672) (lf 16577880275) (lf 16577880275))) (node (node (lf 990878240020267148) (lf 94568939651116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 954849989938020382) (lf 4094009373) (lf 4094009373)) (node (lf 1007699) (lf 891797947900542990) (lf 1007699) (lf 1007699)) (node (lf 2056427) (lf 6493992581253686394892) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 8707800033984021921814) (lf 4764803079)) (node (lf 1044936280432230564) (lf 138546787516483) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 48933703852041) (lf 7527136372163099492404) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 1130512369127571492) (lf 1892515) (lf 1892515))) (node (node (lf 1215997189164187654) (lf 3318163) (lf 9076861023945032040484) (lf 1215997189164187654)) (node (lf 1369155862660497452) (lf 963880281084444744) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 999913480043151502) (lf 9298122889031309770816) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 110016824881924623630630956) (lf 1130534361642156102) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 100615985488007) (lf 819740898585133084) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 9371846795140289593372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1130504670667014152) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 828737101985218568) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 999903581552459918) (lf 954862087988478004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 810742498443296812) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 1130494775867523092) (lf 1663131) (lf 1663131)) (node (lf 1148555360443547838) (lf 7674584203072756809742) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 972874282441244704) (lf 13356032135)) (node (lf 26941055082509) (lf 1134992877669023772) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 8265105214304626065460) (lf 15638143177) (lf 15638143177)) (node (lf 16443613413) (lf 1130522264866586662) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059469) (lf 3482023) (lf 8560226100085774745656) (lf 114908697059469)) (node (lf 12282405043) (lf 1144031962760986710) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 9371909869724328706120) (lf 15101206729) (lf 15101206729)) (node (lf 69826438291503) (lf 1130531064315183192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825393673) (lf 783715955963707422) (lf 3825393673) (lf 3825393673)) (node (lf 12953526453) (lf 1144000075715706908) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 698136016963354636) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365782) (lf 8781442887394336833544) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1400995) (lf 100063074869302) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 900814490990870572) (lf 17114325151) (lf 17114325151)) (node (lf 15101304989) (lf 82471626735638) (lf 15101304989) (lf 15101304989)) (node (lf 8389533793) (lf 6493992585651732906004) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 8781587009179482718228) (lf 1335429)) (node (lf 12282355879) (lf 1144024264971190339) (lf 12282355879) (lf 12282355879)) (node (lf 14295834757) (lf 7084369475098456277038) (lf 14295834757) (lf 14295834757)) (node (lf 14967038111) (lf 90170355646496) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143932939) (lf 3162439) (lf 1071975465952673824) (lf 42333143932939)) (node (lf 1433647) (lf 963865987433283630) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 918834387058524214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 1062946279485440048) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 94567664214060) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 8264916049926136627228) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879316) (lf 9298167936022699835476) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722695729) (lf 1108015258960576620) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 7822284265248361283614) (lf 2056371) (lf 2056371)) (node (lf 119311374647496) (lf 1130537656284774412) (lf 119311374647496) (lf 119311374647496)) (node (lf 7852466233) (lf 9003074032256896827400) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 7674593214670058078230) (lf 11074084997)) (node (lf 15637733513) (lf 1008923970718318659) (lf 15637733513) (lf 15637733513)) (node (lf 118210990497927) (lf 954858786031042606) (lf 118210990497927) (lf 118210990497927)) (node (lf 123709823844560) (lf 129752774836256) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 95118293049477) (lf 3490133) (lf 8781442902787499622436) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 1135007171320184886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415695) (lf 9298059838636526469184) (lf 14027415695) (lf 14027415695)) (node (lf 16040960235) (lf 1130537659237564472) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 138549405024380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 7379562406379015110684) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 698136016694919176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 7305577260705321746440) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 1144008874291871788) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 963857189192777758) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 972862741193359374) (lf 1810643) (lf 1810643)) (node (lf 139104664527037) (lf 9002803818478277361676) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617434119) (lf 3375405) (lf 792723697592205344) (lf 2617434119)) (node (lf 1044936280432214152) (lf 1144052852273938499) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027399367) (lf 864790092018352180) (lf 14027399367) (lf 14027399367)) (node (lf 1089999768121016482) (lf 1062939682415673380) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 87420906365063) (lf 3514795) (lf 9076770953051996094502) (lf 87420906365063)) (node (lf 106114751783085) (lf 1144024266179592264) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770662473870) (lf 9371954901322555981888) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127639725) (lf 1130538759688732742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 819742003734659206) (lf 918820090991370268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655861) (lf 9371864809538799108124) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 936833943771676680) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 1062924286098145288) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 53328528793629) (lf 1008905283517022260) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228243487) (lf 8264961094718503436332) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 891797948303196180) (lf 6510321741) (lf 6510321741)) (node (lf 8523849841) (lf 8707538824106122330132) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1188989884648439812) (lf 3522869) (lf 1098975073886666784) (lf 1188989884648439812)) (node (lf 59927477723173) (lf 864777999537930270) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013001) (lf 9371954894725486215220) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 1071947981182058534) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697043081) (lf 3187075) (lf 8560226107782356140102) (lf 114908697043081)) (node (lf 16308953267) (lf 138548129792112) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 1135017065582559304) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718443) (lf 1130534362850115672) (lf 17114718443) (lf 17114718443))) (node (node (lf 3825475605) (lf 819741998096760862) (lf 3825475605) (lf 3825475605)) (node (lf 1007677) (lf 9371720695450234617886) (lf 1007677) (lf 1007677)) (node (lf 6510288983) (lf 738675560435449868) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 7969822176946659196936) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 55528894341157) (lf 918839882200670272) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362477601) (lf 7896161321232462676012) (lf 4362477601) (lf 4362477601)) (node (lf 16980353229) (lf 792718756635082774) (lf 16980353229) (lf 16980353229)) (node (lf 925761) (lf 9002758786880050085908) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 9076861015148939018260) (lf 1204363)) (node (lf 15503515783) (lf 112157702848579) (lf 15503515783) (lf 15503515783)) (node (lf 116561924391044) (lf 9297978763947629002798) (lf 116561924391044) (lf 116561924391044)) (node (lf 1843297) (lf 101163324604448) (lf 1843297) (lf 1843297))) (node (node (lf 9887797121270128132100) (lf 3457353) (lf 1099008059235991584) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 1144009972528431150) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480331) (lf 963870383332311094) (lf 15906480331) (lf 15906480331)) (node (lf 16577781959) (lf 1130537658700693552) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704491029) (lf 100065222352950) (lf 5704491029) (lf 5704491029)) (node (lf 9002839869819446395028) (lf 783712104586002460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530389) (lf 1008923971792142422) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584161873) (lf 1130538762373087342) (lf 7584161873) (lf 7584161873))) (node (node (lf 18143888187405) (lf 819749701120606252) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150015983770) (lf 9298023791147809767454) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761939) (lf 698140415144149006) (lf 761939) (lf 761939)) (node (lf 7047159865) (lf 8707529812508821061644) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1155205) (lf 3440927) (lf 9002803823975835500566) (lf 1155205)) (node (lf 12416491657) (lf 1144031961552699459) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 1135002771931398190) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 135250333057056) (lf 843843) (lf 843843))) (node (node (lf 7526974222789667537028) (lf 3424599) (lf 7674737337554715590692) (lf 7526974222789667537028)) (node (lf 8781505959783715618958) (lf 954868683783176256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 918839884616663104) (lf 16040730767) (lf 16040730767)) (node (lf 16040943787) (lf 972886377069330459) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080563207) (lf 734173611149213724) (lf 2080563207) (lf 2080563207)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1130485978969063432) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 8707529810309797806088) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86440483642843358226989070) (lf 900815593925050414) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12685058205) (lf 9371954882630858309662) (lf 12685058205) (lf 12685058205)) (node (lf 1827027) (lf 1071941932995690510) (lf 1827027) (lf 1827027)) (node (lf 1139548160517701820) (lf 9003074034455920082956) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10134560903) (lf 3522861) (lf 1107975676205760544) (lf 10134560903)) (node (lf 15772000427) (lf 810733704497758236) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 9298059832039456702516) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 792724804284579878) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745239183) (lf 3211625) (lf 8707836077074692112432) (lf 11745239183)) (node (lf 106114751783057) (lf 1144026465202847820) (lf 106114751783057) (lf 106114751783057)) (node (lf 62128917192781) (lf 918844282663174216) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135037413930598604) (lf 1130531063778312272) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 963870386419851398) (lf 1008892084880957468) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 466999) (lf 9298113862040845713436) (lf 466999) (lf 466999)) (node (lf 135804116066455) (lf 1130531058946473992) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 7674584199774221926408) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362346525) (lf 1135006073083625524) (lf 4362346525) (lf 4362346525)) (node (lf 12953575599) (lf 7379562415175108132908) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 1130531059751780372) (lf 8389369941) (lf 8389369941)) (node (lf 1040481) (lf 792714901499150356) (lf 1040481) (lf 1040481)))) (node (node (node (lf 9731907717) (lf 3506487) (lf 972878680487821344) (lf 9731907717)) (node (lf 130304007577771) (lf 86871083188254) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1107976778201088038) (lf 7986815079) (lf 7986815079))) (node (node (lf 936828446616682632) (lf 3441021) (lf 9076861042636729712710) (lf 936828446616682632)) (node (lf 31339638464533) (lf 7379409283991684235292) (lf 31339638464533) (lf 31339638464533)) (node (lf 7718215763) (lf 954875278705459276) (lf 7718215763) (lf 7718215763)) (node (lf 17114718383) (lf 1130533264412213352) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155861) (lf 918823944785068062) (lf 5973155861) (lf 5973155861)) (node (lf 94905178124558540946620442) (lf 7084360459103108497438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 729175) (lf 891797947766325260) (lf 729175) (lf 729175)) (node (lf 7986913369) (lf 7674737322161552801800) (lf 7986913369) (lf 7986913369))) (node (node (lf 10773348927598900822020) (lf 1008911880586788928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194305118384) (lf 8265105209906579554348) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338135) (lf 891797948437413910) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 8560081965106489327636) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 8707691946493453205524) (lf 286725)) (node (lf 8412526040113556504708) (lf 1135012667535679552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115490054320) (lf 1144008871808729132) (lf 106115490054320) (lf 106115490054320)) (node (lf 8523603999) (lf 1044920335768289302) (lf 8523603999) (lf 8523603999))) (node (node (lf 11476770955) (lf 3473723) (lf 972886377069330464) (lf 11476770955)) (node (lf 130303739076749) (lf 918828891647868972) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 9298023804341949300790) (lf 1663115) (lf 1663115)) (node (lf 7449927719) (lf 1130512369932877872) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3408255) (lf 9076861048134287851600) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9297870667660967264284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 7584211049) (lf 1130538761970434152) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573028833030750228) (lf 1008893184392585246) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 2056381) (lf 9297969747952281223198) (lf 2056381) (lf 2056381)) (node (lf 729161) (lf 1044920335097200652) (lf 729161) (lf 729161)) (node (lf 7986815033) (lf 8560226073697495678984) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 872488965) (lf 3408153) (lf 972859988789952534) (lf 872488965)) (node (lf 11208532105) (lf 1008922875703066708) (lf 11208532105) (lf 11208532105)) (node (lf 12027736550504451858498) (lf 8265006131814288850990) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 106389051217826615441096736) (lf 138001997414432) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 112710479093899) (lf 3539277) (lf 7674593222366639472676) (lf 112710479093899)) (node (lf 91276186993368266130636814) (lf 98965711093812) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323533) (lf 1135007169977909302) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161895) (lf 1130512370469748792) (lf 7584161895) (lf 7584161895))) (node (node (lf 99516339626117) (lf 112159850332227) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237781) (lf 1144037459111051360) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 7305541231908302716936) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 963864884029186092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 9371846796239801221150) (lf 4094074925) (lf 4094074925)) (node (lf 1007711) (lf 1130494775464869902) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 972854491231813644) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 7674737329858134196246) (lf 1006706695)) (node (lf 15637815433) (lf 1144037461594194016) (lf 15637815433) (lf 15637815433)) (node (lf 48933166964745) (lf 9297978767246163886132) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 1130500274499485732) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3440987) (lf 9002947946860493013028) (lf 1171471)) (node (lf 62126769446959) (lf 1144019868133081152) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040648847) (lf 9298113881832055013440) (lf 16040648847) (lf 16040648847)) (node (lf 68727060930605) (lf 1062958374113345606) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447049751) (lf 810737553593761820) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 8265042150715703230492) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 792718755695558664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664330421) (lf 9002686722688942260232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 855771350710796430) (lf 864790088998453300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1130538755930636302) (lf 2056403) (lf 2056403)) (node (lf 140204310388927) (lf 792711602964267022) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 828759092217905184) (lf 13355835527)) (node (lf 26941055131685) (lf 954848892573876252) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564335817) (lf 8265096207105371308084) (lf 14564335817) (lf 14564335817)) (node (lf 16443580645) (lf 936839992360697894) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 3195245) (lf 9076897059339120836656) (lf 6420178585566483398790)) (node (lf 864788446912544912) (lf 1008923973939626070) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027432137) (lf 9371900862525073948744) (lf 14027432137) (lf 14027432137)) (node (lf 1135037413527748780) (lf 1130537660848177232) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2214780937) (lf 1144003926019784732) (lf 2214780937) (lf 2214780937)) (node (lf 106115288719541) (lf 9298167905236374257692) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 1130537656016338952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323383) (lf 7674638242969750470664) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 319523) (lf 963870381587324982) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 7822320301741961707564) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 1130537656821645332) (lf 15101305045) (lf 15101305045)) (node (lf 1024113) (lf 1062930883167911956) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 9002902902068126203924) (lf 1106053)) (node (lf 10847144912193109418018) (lf 1008916274136809539) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14295867593) (lf 8264952088618760306734) (lf 14295867593) (lf 14295867593)) (node (lf 15101321375) (lf 1130534358420930582) (lf 15101321375) (lf 15101321375))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 1071971067906097184) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1144008873016803372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 900819988549009462) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1130522265537675312) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 89620802043934) (lf 9076870070726705397868) (lf 12013723795)) (node (lf 101716973625493) (lf 7084324429206577840156) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200349672429731860) (lf 8265105231896812109908) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856716849) (lf 1130537662727225452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 237595) (lf 1144003926154002462) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 819742001116659742) (lf 2056383) (lf 2056383)) (node (lf 123709622493385) (lf 1071941932861472780) (lf 123709622493385) (lf 123709622493385)) (node (lf 958521) (lf 9002983960264349253640) (lf 958521) (lf 958521)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 6493992586751244533782) (lf 2483200005)) (node (lf 15637815463) (lf 1135023662652096579) (lf 15637815463) (lf 15637815463)) (node (lf 12027736550504384708614) (lf 900815590502498350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709958095064) (lf 118755510911008) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95118293082253) (lf 3391829) (lf 7969786163542802956324) (lf 95118293082253)) (node (lf 131403519221903) (lf 900819990696493110) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 7896107289032050409536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108541542600) (lf 1062950677531951160) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954848892909928580) (lf 123154966773827) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93694038668630720082395158) (lf 7084369465202851627036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443482325) (lf 129752774959212) (lf 16443482325) (lf 16443482325)) (node (lf 16577880243) (lf 6051198663690790535176) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282651873428) (lf 94565516730412) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107757) (lf 9298113863140357341214) (lf 8389107757) (lf 8389107757)) (node (lf 679963) (lf 1130512367651176462) (lf 679963) (lf 679963)) (node (lf 2072701) (lf 7674584201973245181964) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 9076770944255903072278) (lf 1543626759)) (node (lf 1044931881714614408) (lf 139648916504688) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874249) (lf 7822284277342989189172) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 1130517866685792292) (lf 1990891) (lf 1990891))) (node (node (lf 1215997190170861574) (lf 3375457) (lf 9002803832771928522790) (lf 1215997190170861574)) (node (lf 1369155863667154990) (lf 1008916277358231624) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1071971074081079438) (lf 9371909865326282195008) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 110016382146554406048989228) (lf 1098987171132375110) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532423) (lf 864776894858919964) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 7822338307344378200092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 891787497707888648) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513849524) (lf 891787497707929608) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8191210140077751713934) (lf 954862082686738484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 792718756500865044) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555359906676926) (lf 7969885230639977381902) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 1044931877552914464) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 1144000076923781148) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564270217) (lf 963869283820683316) (lf 14564270217) (lf 14564270217)) (node (lf 1941733) (lf 1044926383417786406) (lf 1941733) (lf 1941733))) (node (node (lf 97316511015049) (lf 3252619) (lf 9076770962947600744504) (lf 97316511015049)) (node (lf 12148170899) (lf 123154966904928) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 1008916275210747976) (lf 14027399313) (lf 14027399313)) (node (lf 13503521126143666995246) (lf 1062968269717995608) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5972877321) (lf 810737553727979550) (lf 5972877321) (lf 5972877321)) (node (lf 105565532897460) (lf 9372080982320913285148) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106603593) (lf 698139315498287116) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280365750) (lf 9002803816279254106120) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1466531) (lf 1135007172595253302) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 9298059827641410191404) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 738675561106538518) (lf 14832804045) (lf 14832804045)) (node (lf 8389533761) (lf 7674584206371291693076) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 9002983966861419020308) (lf 1138823)) (node (lf 11745419399) (lf 954875276826345539) (lf 11745419399) (lf 11745419399)) (node (lf 15369674957) (lf 7379517380278345973806) (lf 15369674957) (lf 15369674957)) (node (lf 2089183) (lf 91269867290656) (lf 2089183) (lf 2089183))) (node (node (lf 42334217805837) (lf 3227975) (lf 1098997064119549984) (lf 42334217805837)) (node (lf 26941189349415) (lf 1008901983707070510) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601153036) (lf 954863184077553718) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577847527) (lf 1071953478740197424) (lf 16577847527) (lf 16577847527))) (node (node (lf 1946329107) (lf 95668451541038) (lf 1946329107) (lf 1946329107)) (node (lf 6936804533563976614036) (lf 774704905331245084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262711230484) (lf 9371954912317672259668) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7584194641) (lf 1130538762238869612) (lf 7584194641) (lf 7584194641))) (node (node (lf 1269907) (lf 783720897659125804) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 7896071241543333707806) (lf 1400987) (lf 1400987)) (node (lf 123159866687688) (lf 1107970729880502284) (lf 123159866687688) (lf 123159866687688)) (node (lf 860249) (lf 9076861008551869251592) (lf 860249) (lf 860249)))) (node (node (node (lf 1122437) (lf 3522845) (lf 9002758787979561713686) (lf 1122437)) (node (lf 12416589989) (lf 117655261069379) (lf 12416589989) (lf 12416589989)) (node (lf 15503909063) (lf 1008901981559586862) (lf 15503909063) (lf 15503909063)) (node (lf 843877) (lf 130852286480416) (lf 843877) (lf 843877))) (node (node (lf 112710479093893) (lf 3539285) (lf 9002803831672416895012) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 1144014370574942262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988999) (lf 9371846814931498893376) (lf 14966988999) (lf 14966988999)) (node (lf 15906726091) (lf 1130538758749208632) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087519248516) (lf 138548129792067) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407757334) (lf 7527136358968959959068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 698139315229851656) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 7674512142180183867400) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 810743601377476654) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953559197) (lf 9371909846634584522782) (lf 12953559197) (lf 12953559197)) (node (lf 1810635) (lf 1044920335231418382) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 8707691942095406694412) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 936838887815544864) (lf 4764917767)) (node (lf 1400875) (lf 711654512695427100) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 9298023803242437673012) (lf 14564270279) (lf 14564270279)) (node (lf 1876069) (lf 1071946881670430756) (lf 1876069) (lf 1876069))) (node (node (lf 9731956871) (lf 3162467) (lf 9076861025044543668262) (lf 9731956871)) (node (lf 97318524526737) (lf 1008918476381487180) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 1135012667536048192) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 972891879123910736) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963857191810515078) (lf 954848888547205148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 7896161312436369653788) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 972852292208517128) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 1098953083653980168) (lf 2023543) (lf 2023543))) (node (node (lf 4362346527) (lf 1008905279020490804) (lf 4362346527) (lf 4362346527)) (node (lf 8523341871) (lf 819749697698054188) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717)) (node (lf 8523849825) (lf 9002686729286012026900) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 9731907719) (lf 3359031) (lf 1107982273275625504) (lf 9731907719)) (node (lf 59926403915789) (lf 900806796556959774) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 1135006070466281524) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876133) (lf 1130534359494672422) (lf 1876133) (lf 1876133))) (node (node (lf 114910844559501) (lf 3219847) (lf 8707800060372300988486) (lf 114910844559501)) (node (lf 8929043885775664726162) (lf 139647641436272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 1144024264971518024) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773485231) (lf 1130537661385048152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972959253) (lf 864777994370547742) (lf 5972959253) (lf 5972959253)) (node (lf 516147) (lf 7084333437505344225310) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 747682759690207244) (lf 6510288983) (lf 6510288983)) (node (lf 9372058511608756486326) (lf 8560117987306438590472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10773132750418740527108) (lf 954868679756505152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 96716463925156082222497824) (lf 8265096202707324796972) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 14832738461) (lf 792716006044074006) (lf 14832738461) (lf 14832738461)) (node (lf 794689) (lf 6789194534027151147028) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1335435) (lf 3162383) (lf 792716001010778134) (lf 1335435)) (node (lf 100617059360903) (lf 1135019264605519939) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358017413252) (lf 9371765740242601426990) (lf 125358017413252) (lf 125358017413252)) (node (lf 6510321697) (lf 138001057775648) (lf 6510321697) (lf 6510321697))) (node (node (lf 86321394720907) (lf 3375437) (lf 1108015258624950304) (lf 86321394720907)) (node (lf 61026184060943) (lf 864790094165835828) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980237) (lf 9371909859828724056118) (lf 13758980237) (lf 13758980237)) (node (lf 16577781927) (lf 1107982273275625499) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704687637) (lf 105564056191040) (lf 5704687637) (lf 5704687637)) (node (lf 9002857884217955877012) (lf 7084360458003596869660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416787) (lf 9371954913417183887446) (lf 16443416787) (lf 16443416787)) (node (lf 7584161841) (lf 1130538762775740532) (lf 7584161841) (lf 7584161841))) (node (node (lf 85835946946058649289785356) (lf 900814494413422636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 9371810767442782191646) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 1130485979371716622) (lf 761931) (lf 761931)) (node (lf 13872483031964266987576) (lf 9002677717688710758412) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 9076590800270807924758) (lf 11074183301)) (node (lf 15637880997) (lf 123156241973344) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852103) (lf 1144009971320356910) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 135248185573408) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046280383705464964) (lf 3490135) (lf 7969930278730879074340) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 963875883037933632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 9298077853035035983936) (lf 16040681671) (lf 16040681671)) (node (lf 9224444023324234301610) (lf 972886381565771846) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691241495) (lf 711654507528044572) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 864776897878818844) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 85221278220296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 9002677715489687502856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664234464075638292494) (lf 1008901980485607470) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091061) (lf 1134993975838375966) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 1130534357884059662) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 9076861010750892507148) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 792724797103849504) (lf 11208302727)) (node (lf 11745452171) (lf 819740903752515612) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 9371846808334429126708) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 1130500274633703462) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480971) (lf 3228009) (lf 9076770958549554233392) (lf 10671480971)) (node (lf 12953460909) (lf 1008922874427998292) (lf 12953460909) (lf 12953460909)) (node (lf 1513262256791060552) (lf 9298077857433082495048) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135037413930598572) (lf 1062963871671484496) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7896026205551422750854) (lf 89620667564060) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 9371900838335818137628) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 1062934733338279944) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 9002749773083725561864) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6509830173) (lf 1135006070465912884) (lf 6509830173) (lf 6509830173)) (node (lf 12953575583) (lf 7896071249239915102252) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 1062934734143586324) (lf 6241820701) (lf 6241820701)) (node (lf 1040449) (lf 828743699054985236) (lf 1040449) (lf 1040449)))) (node (node (node (lf 13490069641) (lf 3522871) (lf 1062950674377408544) (lf 13490069641)) (node (lf 130303739125901) (lf 1144001176435408926) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 7822284278442500816950) (lf 1679563) (lf 1679563)) (node (lf 7047274567) (lf 1130538757541249062) (lf 7047274567) (lf 7047274567))) (node (node (lf 7674638247921714299016) (lf 3506557) (lf 8560262142076933308496) (lf 7674638247921714299016)) (node (lf 64325255864357) (lf 7526983236581629083676) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 9298113888429124780108) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 1071984265065775208) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825475593) (lf 918821190502998046) (lf 3825475593) (lf 3825475593)) (node (lf 1564861) (lf 7379508364282998194206) (lf 1564861) (lf 1564861)) (node (lf 6510288981) (lf 1130512367516958732) (lf 6510288981) (lf 6510288981)) (node (lf 7986913337) (lf 7969885227341442498568) (lf 7986913337) (lf 7986913337))) (node (node (lf 12148121765) (lf 1008911876090257472) (lf 12148121765) (lf 12148121765)) (node (lf 869299194305118384) (lf 963864885774172204) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523620447) (lf 1130512368188047382) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 8707655917696434176020) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 9002839851673342902292) (lf 548869)) (node (lf 1368103) (lf 1144019866924638272) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 1130531059885998102) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 3522875) (lf 1044943972181000224) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1008900884195442732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 9371810780636921724982) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 936845489918836784) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 3441023) (lf 9003056061838852423768) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 9371657643955939688476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089988771796639890) (lf 1135019264605814860) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856913489) (lf 1071986464089030764) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573028833030750216) (lf 86868935335966) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1564851) (lf 7084369466302363254814) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 1130531059214909452) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986683961) (lf 8707800026287440527368) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 1044917583901622294) (lf 1409359877)) (node (lf 15637733541) (lf 1008922871206674499) (lf 15637733541) (lf 15637733541)) (node (lf 12027664485213765386246) (lf 864786793483468846) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123710025179345) (lf 114359611818016) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 86321394720901) (lf 3178833) (lf 6789194542823244169252) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 1135006071808557108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906611405) (lf 1144014369366868022) (lf 15906611405) (lf 15906611405)) (node (lf 7584161865) (lf 1130517868027969592) (lf 7584161865) (lf 7584161865))) (node (node (lf 117108525670533) (lf 116557896908867) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 810733702350274588) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443449557) (lf 9372081019704308629600) (lf 16443449557) (lf 16443449557)) (node (lf 16443662547) (lf 7674476113383164837896) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572181645) (lf 1008900885470511148) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 918821192918990878) (lf 4094074909) (lf 4094074909)) (node (lf 778267) (lf 792718756098211854) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 1098955282677235724) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 8560181045397803286550) (lf 1543577607)) (node (lf 15637880969) (lf 1144037459110920259) (lf 15637880969) (lf 15637880969)) (node (lf 57729259986953) (lf 9371765743541136310324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 828752501791981604) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879698046982) (lf 3473755) (lf 9076734923155465437220) (lf 9961448981879698046982)) (node (lf 62126769446957) (lf 918844284810657864) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845455) (lf 8265105220901695832128) (lf 16040845455) (lf 16040845455)) (node (lf 62129722466349) (lf 1130533262130511942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985488019) (lf 810733699330375708) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 900805694897848348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 1130500272620437512) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 738665108095631368) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 999886538786652302) (lf 900818892459933748) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 7084360466799689891884) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 81372115107860) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678942) (lf 1107963581577822222) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 891809487940616224) (lf 11208417415)) (node (lf 24741897609229) (lf 1008892088102420508) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638077641) (lf 954862084565925940) (lf 15638077641) (lf 15638077641)) (node (lf 1908965) (lf 1130517866820010022) (lf 1908965) (lf 1908965))) (node (node (lf 79724190736521) (lf 3244397) (lf 7674737348549831868472) (lf 79724190736521)) (node (lf 1466419) (lf 117657408766038) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 963880278936961096) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 1130538760359821392) (lf 1957999) (lf 1957999))) (node (node (lf 3825475607) (lf 1144000075715338268) (lf 3825475607) (lf 3825475607)) (node (lf 12416639157) (lf 9371954881531346681884) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1107970729612066824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 8560081958509419560968) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 1008906383028650038) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7896107278036934131756) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 1130538756333289492) (lf 15101305037) (lf 15101305037)) (node (lf 1024097) (lf 1098959680723746836) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 9076689878363098628116) (lf 1138821)) (node (lf 10847144907794593103878) (lf 109958679560259) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758963845) (lf 810743597954924590) (lf 13758963845) (lf 13758963845)) (node (lf 1827031) (lf 1130537656955863062) (lf 1827031) (lf 1827031))) (node (node (lf 1155085) (lf 3440961) (lf 1107999865461932064) (lf 1155085)) (node (lf 8707709974640019669132) (lf 864786795630952494) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285802504266) (lf 9298059833138968330294) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577798375) (lf 1044931880975925296) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 86871082819614) (lf 9076897092324469669996) (lf 14161207443)) (node (lf 134702591025317) (lf 7379472334386467536924) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 963886876006727764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 1108015258624950299) (lf 7584194665) (lf 7584194665))) (node (node (lf 253979) (lf 1144001175226966046) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 7379562407478526738462) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638600) (lf 1130534357749841932) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7852597337) (lf 8707908112678497615880) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 7674584207470803320854) (lf 9463472261)) (node (lf 12416508041) (lf 1144030864524427348) (lf 12416508041) (lf 12416508041)) (node (lf 14430052551) (lf 9298059828740921819182) (lf 14430052551) (lf 14430052551)) (node (lf 123709958095056) (lf 138003205521440) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112710479126669) (lf 3424597) (lf 8560081973902582349860) (lf 112710479126669)) (node (lf 131403384971407) (lf 1008906381753581622) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027415751) (lf 8265042170506912530496) (lf 14027415751) (lf 14027415751)) (node (lf 7449976939) (lf 1130533261190987832) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087519248530) (lf 10939924592) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855654) (lf 819740901605031964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803989) (lf 130852286586990) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056519836713138) (lf 6493920521460625080328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873420) (lf 1135001675037114412) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107741) (lf 9371900839435329765406) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608356753915930) (lf 936833944174329870) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389566573) (lf 8707601870102859120652) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 9003074039953478221846) (lf 2617368583)) (node (lf 1044936279761125512) (lf 139646433361987) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745161) (lf 7896071253637961613364) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 972867689868099620) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3408225) (lf 7969822193439333613606) (lf 87420906365067)) (node (lf 1369155863667154988) (lf 109960827371592) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1071978771065159822) (lf 1008911877164236864) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 110016824881924623227781164) (lf 1130537660177088582) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 118209782210711) (lf 900809546141335580) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 918820093407363100) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 891797947497889800) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 936823494652723208) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2214846493) (lf 963869287243235380) (lf 2214846493) (lf 2214846493)) (node (lf 4228309023) (lf 9371756731943835041836) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1130500273425743892) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 9076861011850404134926) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3424565) (lf 1062946276330831904) (lf 1122313)) (node (lf 59926672416781) (lf 774706006990356510) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012041) (lf 1008905280094470196) (lf 15638012041) (lf 15638012041)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059465) (lf 3424633) (lf 9076861034940148318264) (lf 114908697059465)) (node (lf 16308936883) (lf 1135030261064368224) (lf 16308936883) (lf 16308936883)) (node (lf 15101206673) (lf 9298167929425630068808) (lf 15101206673) (lf 15101206673)) (node (lf 13503584177088541573166) (lf 1130533263338471512) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5973155863) (lf 810734798842003486) (lf 5973155863) (lf 5973155863)) (node (lf 516157) (lf 8264916051025648255006) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 698140415009931276) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 7305739390291907379208) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351717) (lf 1144014371850010678) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 7822338316140471222316) (lf 35737953509409) (lf 35737953509409)) (node (lf 16980353237) (lf 747682760361295894) (lf 16980353237) (lf 16980353237)) (node (lf 8389402689) (lf 8707601874500905631764) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 9003056024455457079316) (lf 1204359)) (node (lf 12282290311) (lf 963882476215304259) (lf 12282290311) (lf 12282290311)) (node (lf 14295867525) (lf 7896026214343152943150) (lf 14295867525) (lf 14295867525)) (node (lf 1826975) (lf 137999849668640) (lf 1826975) (lf 1826975))) (node (node (lf 9887652997285959254020) (lf 3293511) (lf 1108004263508508704) (lf 9887652997285959254020)) (node (lf 26941189349391) (lf 95667176210478) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432139) (lf 9371900852629469298742) (lf 14027432139) (lf 14027432139)) (node (lf 16040911047) (lf 1130534360165761072) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465171) (lf 98966986424372) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 9297933718055750565916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368595) (lf 1135023662652325972) (lf 14564368595) (lf 14564368595)) (node (lf 7584194609) (lf 1130537662861443182) (lf 7584194609) (lf 7584194609))) (node (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 123159866671304) (lf 1130538755796418572) (lf 123159866671304) (lf 123159866671304)) (node (lf 860217) (lf 5534689831825006821388) (lf 860217) (lf 860217)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 7305703369191469744150) (lf 10000375941)) (node (lf 11879620745) (lf 1135024764781297750) (lf 11879620745) (lf 11879620745)) (node (lf 14430036103) (lf 9298167915131978907694) (lf 14430036103) (lf 14430036103)) (node (lf 876645) (lf 138005084799008) (lf 876645) (lf 876645))) (node (node (lf 112711552966797) (lf 3359063) (lf 9076590807967389319204) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 900825488254632000) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730823) (lf 7896125303430559924288) (lf 16040730823) (lf 16040730823)) (node (lf 15906726059) (lf 936857584546742342) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 139648916652158) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 7822284264148849655836) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 1130484879457419272) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852433461) (lf 7969660047360073564168) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165847) (lf 819750800632234030) (lf 52229017165847) (lf 52229017165847)) (node (lf 16980123837) (lf 1008893185466564638) (lf 16980123837) (lf 16980123837)) (node (lf 2056413) (lf 1130531059349127182) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 7674737324360576057356) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 1062939679260966944) (lf 4765048839)) (node (lf 3154485291) (lf 774704907478728732) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 7822320306140008218676) (lf 15638012103) (lf 15638012103)) (node (lf 7315726437) (lf 1098968479434702884) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938927759) (lf 3342691) (lf 8560226095687728234544) (lf 96217938927759)) (node (lf 12953460911) (lf 112159850627148) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 1144019866925006912) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 1130522267685158992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386419851410) (lf 963856087936163868) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543159) (lf 8265096193911231774748) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 972862740790706184) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800663) (lf 1107960283042938888) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509830175) (lf 98966986162228) (lf 6509830175) (lf 6509830175)) (node (lf 8523341855) (lf 9297978762848117375020) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 936833944576983060) (lf 6510321693) (lf 6510321693)) (node (lf 8523849793) (lf 738671705165398036) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 110510650499207) (lf 3408183) (lf 891813885987192864) (lf 110510650499207)) (node (lf 90673421238059478307651620) (lf 963857191340261406) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906121) (lf 1144013269855240244) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 1098969578946330662) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559497) (lf 3375485) (lf 8560262136579375169606) (lf 114910844559497)) (node (lf 1482805) (lf 1144052853481914492) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9372081006510169096264) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1130538760896692312) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825377289) (lf 900809546275553310) (lf 3825377289) (lf 3825377289)) (node (lf 1007679) (lf 7895990176750040891422) (lf 1007679) (lf 1007679)) (node (lf 5973401673) (lf 792718755963994124) (lf 5973401673) (lf 5973401673)) (node (lf 974965) (lf 8707691939896383438856) (lf 974965) (lf 974965))) (node (node (lf 10773348927599370608674) (lf 963875879145439267) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115691389105) (lf 954857686519414828) (lf 106115691389105) (lf 106115691389105)) (node (lf 16980353181) (lf 1130500273559961622) (lf 16980353181) (lf 16980353181)) (node (lf 7584096321) (lf 7305703368091958116372) (lf 7584096321) (lf 7584096321))))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 828744798566613014) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1144026466477916236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125358554284164) (lf 7379562416274619760686) (lf 125358554284164) (lf 125358554284164)) (node (lf 6510288977) (lf 108856349032475) (lf 6510288977) (lf 6510288977))) (node (node (lf 95117487743115) (lf 3391821) (lf 1108016358136594464) (lf 95117487743115)) (node (lf 25841409253391) (lf 900818891184865332) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832771277) (lf 1008906379606097974) (lf 14832771277) (lf 14832771277)) (node (lf 15503777959) (lf 1107982275759226928) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 105562780491840) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916693) (lf 1135024762163953750) (lf 14295916693) (lf 14295916693)) (node (lf 62129454063665) (lf 5460866824533992112136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85837127537679366701088780) (lf 900814488306475052) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362575925) (lf 8265042151815214858270) (lf 4362575925) (lf 4362575925)) (node (lf 1007709) (lf 85221680873486) (lf 1007709) (lf 1007709)) (node (lf 1024123) (lf 7674521151578461880332) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1220741) (lf 3522847) (lf 7674674279463350894614) (lf 1220741)) (node (lf 15637717129) (lf 123152819290179) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874311) (lf 7084369478396991160372) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 138005219033120) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582794) (lf 3539287) (lf 8560226089090658467876) (lf 7527046286980976582794)) (node (lf 1450033) (lf 1008911879311720512) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 7896161332227578953792) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 1130522267014070342) (lf 1941613) (lf 1941613))) (node (node (lf 5838725143) (lf 774708756574732316) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669463) (lf 9298023790048298139676) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 738675560167014408) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 6124994647185017716744) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86441664369572614550798358) (lf 1135002774548742190) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 1144001175227334686) (lf 12684992669) (lf 12684992669)) (node (lf 2056415) (lf 1098963530759962638) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 666610812324053006) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 891803990382395424) (lf 13355786375)) (node (lf 15772016811) (lf 864776900026302492) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 7822338320538517733428) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 1130504672680280102) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480967) (lf 3309929) (lf 8707908134668730171440) (lf 10671480967)) (node (lf 11879686289) (lf 116557897138260) (lf 11879686289) (lf 11879686289)) (node (lf 1513271052884082760) (lf 9371864833728054919240) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1067481769849749676) (lf 1071971070926241872) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2214780949) (lf 85769423708188) (lf 2214780949) (lf 2214780949)) (node (lf 4362543157) (lf 963856089681149980) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 1071941932593037320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 7305658325498614562824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 53330676293661) (lf 1144013272338382900) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 8265006130714777223212) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 1130533258775068692) (lf 8389369933) (lf 8389369933)) (node (lf 8523751521) (lf 936830091722489876) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 900799099506311300) (lf 3359035) (lf 1098979471933243424) (lf 900799099506311300)) (node (lf 97318390243469) (lf 783720902826508332) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 7896071254737473241142) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 828759098861748272) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845489248256140) (lf 3539325) (lf 8707836094666878156880) (lf 936845489248256140)) (node (lf 64325255864341) (lf 7895918118056491204636) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 9371900864724097204300) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 1130534363923857512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5972959241) (lf 954849988058832926) (lf 5972959241) (lf 5972959241)) (node (lf 1548467) (lf 7822230222052832739358) (lf 1548467) (lf 1548467)) (node (lf 5973385289) (lf 936833944040112140) (lf 5973385289) (lf 5973385289)) (node (lf 974953) (lf 8560181037701221892104) (lf 974953) (lf 974953))) (node (node (lf 11611185285) (lf 105564055928896) (lf 11611185285) (lf 11611185285)) (node (lf 106115624304824) (lf 1008900882047959084) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338079) (lf 936833944711200790) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 8781442893991406600212) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p33689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc4166527f8046009c7f685290cce49f6235841ea4f705f482a5277a4ee42f293cc299041d49de0bf9054a4eb225c930820ea4e7222444c91e8a4e3101c3438537085549be1f58619232d49b600686710a4e107a935c529025949a63c490c4a4b7496c42852678a560c4409852658efe431a931c76f0ee21a548c952619196213a922c64d0df9153e14184ab0179152e2a7854b0b99001e8d988d8800b019c852806921761a2c0308fcb0006000400280070532491410781b310a2222444c842b0a6a14dc0ab833f218d497e14d820ea4bb1c2c166525b91122264214456588b246f22b1c5630b76159292cc4fd0ac1495e39286710ca5059e0b39054a4ab19c429391bea4a7059482a5251865648ea7d6c029004a3eb2927c6870a7610aa926c8cb1021492e34d805f0871492601780e72411468e0f191a2a477079491d524782b2055c00880d900fd49160f28299041e031c921c84d103f23b440f52418aa610e291fc011001a054a91ec00d02a948ee33f805304210c7e27791a486370c7c1bf831aa473183c217855ca46f179491ac6070c5548ce304862ea2b30fa48ac523188ce48be33386aca45b16dc2d883e50f953f860ad8fdd02f241ea0adc17703063f820abc15b002e055a7a3cf2b1eaa0c047a3522b88fa132a914c10702551d4e2f2858d0c551d363a986430e991b9600d80a5224d1b8637286410dc1215e4758856a44f1cd439b8cc490b7224442d522584ae0a9a911c6750409147e28f85cca443020c05c521f8e4a1d2a90ec0dd0041486e37384c8a43319440105217820e055290ac63f0c821bf2470c88911c1484e1ee83fea4231fec46c41f983c600ac13a81f8a41f041c098520d81060392905c60f0b99482604180bc8ee71c943a7476f8ede19243b9520787ba1002897c193225e1732091c12323f148160f492038d3a087a900c5b10b6a13220e4c617039147fe1c083890c670b7420046318c6616c4318488786f6224444351fd8662241c43cc8f110f147ee33884210be214c40d651f98be206b20e5c3e7039506be0c881aea3ef020c05d51f5832e064405d51f389fe1cba8f8c04b239d47be88a812aa3db0c9410851eb809600a48e7489390161fee3fd8893085147a63458429880e10a28f3c5c10995479620380570855478e175839aa3c30e0c1ca8286a3bf00fc09651dd83d21a6432951dba242202a8dcc4412371476623786ac95c32b84553873315412b8639a873715c1475e0398843908623d4406486791da219a8eac6a9041e474e89088d8a39723cc43151b9a372472c03951d1a366229a8e7c407085247360398893239723cc40551c98ef23a828e3c7791dcd471612c82b2a387142c8e0c8fb115f23c445751bf88da46f601a841ea377194c3d4872b0b9946e620381e51092224c108875b085546de23586ac91df0d8c1ad8c829007200c4774425880e10928dac841236723cc44951b183c607e257dcb3303aa2bea8d7c05b00fd46b603191a8a3571a3435651a980d6132a393c7a90e4d469e40c8844a34b182431547278e4e17328d1c2fb0cb600b40fd51a18e8a1ee28cfc1070259030e30c83eb0f9902fe05f800f018546763d386110ece1f2a8cdc18f079e04f40df51998e821cec3295197832607223ddc7a707be182c3e58695076e17a43dd91958d6604d28c9c60b23231e9c1ef87cca31f15048c6d14d1075462e3f287d11a491f863f08cd3199e1f4c66847e18fc234943eb8d228fc31f843f68d26a31317cc3dd440589061eac30a86f30f9a0e2435e41358f4a1ee43dd87250cd6194a097c12f002204d2201c40506fa100a3ffc03f08351ff600587ff0ff9126604384990179209e4788826a30f0fa43e751858cce10628c1c65b03f146061f287c8a2ff14ac2c8517d85e60e6a8bdc5ed095943463488438a19f433c3c190d0a1a71e6c3c290d2a2f30bac1a45177807e04c28bac10702b11f3e3d387cea2e7079c0208020a2e313f42e6516f8bda17328b6cdbd1b7617328b5c675008210728b4c8f51085459e3928770a2cb154c22d8438a2b704241cd408d832e02320ffc1ff004120de8ad8836a2c707a410f5161821a054a8afc10702a54576278862a906717ac419515b92062332093c127024600820e5c6170326038c0e55149832245228acc7a70c2a1bec3e6515783d21a7c10f5155876a100240cc8ed1031451e1db840091cf06448a3487391da239a403c80710e5454e2f483bd22a31e943dd48b7920622da8a7c82d119d215647c8854917b234c45e514d900622ea8a5c8bd11a621ea8a1c191228545262fa9147876a06ba889c5f52225451643788f1105d450e2fb91428f931e9c3e45143878606ba8a0c86f11e223ea89fc80310f20cc289ec68f0d5944ee31f876c91fb201447e51398d2a1db289bc0b5035d44d60f581ed073544ce12c828ca2632234416c8f9105944be08781c890db23e4436492192420082896c56f09f2143a895c4f90a8144a60c685e30341202640488b70a81449e0d781ab077604c2892c2e90661448e338841ea24323cc42448d58ff6235431e486191d6218242ec90310b9447e0838020a23b064c0e5511b89fa14ca88cc88b222f240c41b483d91a620f2480c903120144561b583b107f5444e0c880b710670efc0d74805900a20ca0d6c1910359444635e83950b99) (ReplayFast.packedGroup 6 0x21d64818874915323b4454481791ea205a005c8f300151ac647186b08c7b235c31e45af919216ba461c8c50b5d230646385ae910b23042d74883918616ba1bdc88306f52206442837a8ff322041bd400b8ff2002a400c80100150aa602882a8a46f161c91b528780ae4a1a949c4452525488e0f39222a3e71ea48f941f98cbe07e28f4c05723d146263d29188a2cb01a48b24833832220ca088c19502211cbe3d4872e84c307ac13047c78f4e1f1a3e5c7a70f951f363d387cc835306440d441ab832206aa0d8c191036108160f382048d7b1eac35e47b98f4a1ee23dbc7a50f6d1ed63d287b485eb07b417a41c78326071a0e6c193039907160c981c48f7b1e943de50ab8c2a42aa0b3c69b02cd09ee0f5827aa33b0f948ce40c38f4e030a8abc06b22ad4aa6251841c8523033c010428b85160e0414852a78b6a133a296c0350ce2159420e852d0a3a134294dc0ed01c94a6604080caa49711842a8924aa51f16c42da84caa51719b494d48519112214285ec5b30ab900c6018805b00fe041c8cf8021015e17d424084ac800b00143ca90bca4d311f425650bda17a001493492551c9947560f2829b0e1247528e9d1d30d5149de38e86a8a4b719f492d52118cfa4842932c0070d51497e23e84c88dcb17d437248ad91f222b2898d13107e9393672692772179494e203925ea1731c9c2e6810f0a0d147e297851ea14b1c14354421183ca0842817c1e50cfe4aa2726c0051c9a494c2aa926484f71adc13d4e4da05e42e4929833f214a42e4953833f0ede18641f58e4d0f9949d60f282a9054649d2852c0050d2a4292901c67d1125430e03381e9068a480a85cd0c3217149fe33e8428a4f7000c03952778f2a001292fc539085549760f2925ea48314f445dc5af117623c446251b78cfe49e2863c0870b99431639286712515430e3cb8004a17f1a7c2a984550871238640988e10d5142ee4708812a1571bec8c350a5a2ce49a2817d0c70efe001685f866700093d6e03492408a37146c2e64863898617320b3c0690ab610e2002c167217e1a444318004909319943564167a17e42ac7ad824702cd03360da80cc82cf42ec42490ab1eb60174852868b00b640bc0218407217e42e49558851111222640b3868f24f5059e85c90bf02ce001421d86ad217d42ae85d8005217e111485590bc91cb23d447244d188fa1732266c4cd0b7a1342424d0bb000a42fc42490c3217a11141238f5a903b23cc40e48e991da23a2861d0bf048e430a367c7af0d9d430e85f8f5b215721a48625055a3960b2a424c849251d3fb60f292ac909342ec85f88491fda09147ad4feda17242fc43481771fd921a6333886890c710ec3564849a17e199c8db9277214a42e48558005087642fc93f810720aa0fbc94c884911e6218c356868d21860a6c92e529980ae4a62940c60b0c5d49fe7f690b902e6415293bd0bf0cce46dc8528057217240bc955885111122264345840724ee49ee863853b085949de002843b227a42fa8dbd277236e42f293bc005217e111493b48698a5221a243fc90310fe0dea93bc2331eb546de85f8693043f199c8db4005a17e49f400241678cca4a02002c21f217e059c12380049f970f7c2004005a17e087c0b38f5b24f6429485d868b24a649dc0308fcb008649e442488f3101601cc93f8005217949e60f29278a4a73d6c929902ea4f708c40b3d27b00b6059a93dcf5b24f642e295ac6632519109e2038426a5570c8c9435273806201fa23bc05724e64a1a10fc21f1eb642fc9558476a567490c06552aba556091c85c52ab8d22118c21c92b30ab6431c92092aaa567091c0b3d02f02ce42e2938c05724e149ce9398850a5630ecc1434477843e3d6c85f824708ed1a1e306862e88ef42ec85c8233214a4ac423b8686a56342e402b8167205e41540b981811fda42f408392b125334a1c8f683212532431a958c68b00ae101c4288889113210ac29a85290b254abe065881f11294ab610782cd2397472c42452ab8f0e42f2954c32304214a6e01d929aa54f155419f8156a4e349c493091eca54b11f426751ed83ca47b2951c5350edd07260e4920ca4831a4422f9240a543192c010529f880e0cac927928724c3498444b529d8cc600ec22b929b8956107294cc55502b10aa6341842884f70aa413d808904c14a5e2f4831ea52b012c2145293809649c2948c63523e14a3e34390b8a51714c4188874ea18b3fb40b89054843f42fc10f928b218947b634491eca51b1acc36f528b8d224a2633184570d594a0e33186aca18b42fc10f90bb0cc64a0c85c8231214a4a1401180271f5a49fc7f690bd0956108429890c4a50b1a2c8f8528380961e6485e927f00e6204c4448899250a1e6485e86630d2646da10fd0bf043e49f622b8691245d43163c590c4a4ef090c85550c181b60402408c82d10711a1e3cc90bc843f430485f90bb080e012c93b927f00e6204c408888911962264427821f06424a1c852868721720cf419d90c7249e40ba343d0bf0d0e05ac8174869807e49f2343c04b24fe01cc40888cb109e087c1909287214a21a494190c70d0e47c2943c1e50d16084210fc04b24fe01cc40888cb10d2204c4448899043e4a168f490a4a5031e34862421f8d2607a410f822d04620a4c855928121714a0e34981e904620d1485c821f045a0a4c85592818e2e)) (q (ReplayFast.packedGroup 6 0xc47ca843b08824c82026c165213900c601892fb262643ec02f802f261643bc230807f048e442c98690e3045e435433f92f901ce3f3c8db9255221e213440f884b22d2013c14c823b2196427496a804d000641440fd8553060249d480d5313a61643bc98b867d26254c5e98590ef26264bec0178031261643bc98690e325f24c5c00a805d00b243547e791b7109644848b488d925fa441423980f30476432c251841b017a14a4131901b005a231293bc8d924ed4c5e97d802f261643bc98690e3262e01fc11780f301ce43548828fcf087e4ab298bc46d00614bee98590ef045e435498690e325f641440298247221619fc11d90cb1f7a00ac13588c51082448493c8fcf041e0a6c886916911b64be426290fb263a4bf638f843f0d514bee7de930b21de4c34871823b048e08bc865910b21aa196c135867f2632210442291692242219c46d91b71f9e4bf4882871f0d520b2c21f92faa5fb00c423980ef262e4bf298fc3d922294c2e018930b10d242740b9901aa4cb49942145319805609ac8d8531780ae016c98690e300fe008c019802f21963ef413591b1108244848d99287064223cc988c53508594c16029832304214be6018865924aa443a8abc8af1185229e2d88560806300c498b90ca9037455c8844031a5f2442498690e303de206c07780e7220a3ef4145802b04d6229c87d843d006211bc885865b0e3e231433e8be9a2d2236c3544031a2124be440d80ef220a039c98681ef0516438c7de826b114e43ec21e909d0c42016401a932f133a2fa4828817520360a4491b80310835229e01a930d08b21314453866725ae4ca420f48a7a1c64414886870d221611245f5481ba5f24c348718fcf114e44140798fbd213a00ac135881b21f64c148859309118a2104422912110ce46dc16790d507de4cca982c46909d24b5a40dcfcf25f2229c88280f31f7a020498690e304d600ac234910900a24c1488592d70912026c40a881b2242211c8d8863524f24c62982c8c50cfa110c42091b30af610aa453d31120a23f3c88488a72573188484e48a7a212229c0279304914f4ae402d88a72662442a453d109261a438c224871f09c2229c89091b7263d4cce11790eea66300d4884930d21c63c54788866725ae107c2f6847d2416434487d843d255a4c62905c4fd24154ae698690e30876116423790fb2572442a997c137221243ec2b18539087a2f9a994c5ed24d14c4e123910aa5f300d48849313265243ec98b92f92216016c237807ea65b4b7c42052f9a19600d497c865b088619f402d930d21c601fc11790d508d24414995c71f25c21aa298bd31722114ca601a931308b246ba993c04f053219fc7f653098e3e1c249849104a63f4c7c86a532588b201fa991c4a322094c86882866725514c7e11792f8a60b4354117823326094c7625d9104959714e4565531b8a7210f421552fb85364bec87d53198466435298bc23b047e4c1298ac71f22094c4e8289311a21205a484e41398272002a987cacb027e29d2986c24121de0914985c79722154c2625b910ca60f08b48855305a5f2442a981c617232d4c063cb90eea5ff1e4488752fd897243ea97dc4c522194be63cd90eea2af1e3c88740e38676038c8ab52f78d16015c14d92aa8a4b0ac434c91628523041c148921681c7084c07181568a37149428d525380aa494a13ec27d010b1adc04252f589121b6a957c05105520a7495752f3820e45da978c71f0e0e42ca977c2f323e54bb612f8652a5b74b6c21452eb8b82172c26552e98a621082066c6bb010b0214130404d809a0332481c3dd120547468f491d109b94b9e1f2839aa5cb12a42104337866e0562817c053205d4b8e214870724c94b8646c92dfa36647a296ec6b324ad4b6e8e884de8ddb0504215463791da213431b86eca5b314a420f52d7806a199c20e52d58532460a969c3b503594b461ee81c4a59f2ab40a28aca82230bb408852cd8d1a2122965cab1028a2b9a964c1e900414b1e3369268a24714c489152c580be4342961c6190399392e7248e4b0b994b0630b81c6a57f4adc8f451b7809e46da95ec67f041d4aee34b8438a57319f438f8429256f474427052ad80a244da955d12723d14a7e336841ca4eb041c867524f8b76170c2655247813a00828eac60d223946e62f581aaa343179c31751838196490c1075137a3d21a2c14c91279132214410751118c1248aa869c61707d64472867c15502b20f8c481c61722391bb647486ec91f31a7c21c48f58d1246e2296c4590a5923ce030924691e3064489348ed8cfe4752475c68324e9238e86990ce91af1eac88848d3808a46da465c04924f1232602b929e918f101c92748c583c6460a0adc17d02b522ce3d291a08f771eec8c941a1831a06820ddc18f037507060c781c0912317d489b47b18f3e1ec20fbc1e303ed07d60f181f483f7078c0fd41a3831a068a0d2c18d034906760c6819c833f06340cf41bf831e06fa0dec18f0379082e0f2820a8857101c215420f83ca083a106c1e504191f0e3d087c2885b101c216487d912221f241fc891107d20d6448883490532244414488991a622ca409c889102520064658800912f232c44b48219196208240dc8cb1035228e47588a2913723ac44d486f91e221ba441c8f911051fe647c87f8913f23e444f46b192061ac2442c9031109) (ReplayFast.packedGroup 6 0x4d5c32d823521954d5e38d86a8a5cb19d49725355896e0002989d10d21aa00c47ca80271f9e011400091b7109e4934039816102f2113422390512212441487d869722c94bee0188f95004e443486a8fcf008a0004346931321f61a2c12190e324f2213c92692fb00e54d4e30f84e2a66347a487d5321a49a01ca886d10d22164cc499053158c264472984c72905e9499e0188f95088e499c87d5243917214f2886c001248643ec0359267006244348718f151e224c243ca910908aa23e456784b7097a069c07e84a90a424b6e01d841aa5b3115496c524380623e5488690e31f9e111c33e924322124d54014802521963ef4111935321de128c98a92daa6ab19f40188f9525ff111c8f8524380623e54223867d1f9e01144499242a5b700c47ca80452696432c02086750cfa111c9a9848925fe107c23292db22094bfe29392fea6a700c47ca934d0a52406c9a8c02723e1490e0188f9500e600a40c192432195499e000803124ce3e529a7c65b26314d3633a804108414d2e33e844700524d2632d92b2a60f1aec130510da21a4c1a99bc6150e094c062268447220a12dc87d5267889a12dc882510d84524c02382c3e50f95013632686410e9d0006382804d20a2499c0008fbd00623e5446f924d268e3f3c030933700623e540008fbd24ce237c852d24d262d205632d86790e122fa498c4705a21a499c40a910b0e0a432c32d867921494d1e0129343808a01ca985c107061a04c2382d10d102a442c382930b22124d0c92688df24ce00047de910d102a442c33c80311f2a1aa432a86590082443c99c852721f6115420f530ba686202c890910d102a442c0188f95268e4354024925d26154d1e40a910b0f36490a9a1c04d20a200c47ca934300864cde024804b21aa43ec85f9336a687499c0188f9500023ef498bc02500e54c2e871879b046a43ba972c041083d4ae601286790e0e4ace4708072a4cf499c0269050a4cf00047de8815221600c47ca844d220a111c87d844f221244348b2869f097243547e780490546020495984be809b00c40268f948a9b12bc0d3c54d0a8e1732000c815221600c47ca800108761134223844f220a43ec884803b09464d1420d863f0a52459480d816120a1000640a910b034e432c32d910d0cf2499c000924d11be4292933d26721f600c47ca80470092011482890d51f9e42740bf817d221243bc2a980e28003000401880731f29069e0d39316a487088c87741a78072079c000926721f6443440a910b0cf200c47ca92431f9e020c0328021020e41440238073249a237c0d380eb220a1c1c35486592686443a0d3c0311f2a00e493390fb03ce490c7e78065010600840839051008e0004039880f1152042c93390fb102a442c8868f151e2212e44319105034e1c1c26f848923ed490e01c80012572490c87152b980623e54022910d102a442c33c8709053a01cc407924d10ce237c16586a904c619649118313221d490e0188f95008a000403980311f2a011440a910b221a202c890822121aa12fe15192bc8003499c87d8815221644340188f951e2a3c440008023000600a401390cb203619d49a292b9097e3f3c972822121aa0a8c065924325794b96886881522164414383867900623e5487192d5159e435422a82232615130e0c190ee897f19d4041806522e6042c25f84c310c6147c97252b9a4ce43ec0188f950052432c33a9345257244129a2c45325514ae640a910b004600c47ca80292196009c80d9343221e196493390fb221a19e438386a911ba22a426f84e1091245ac22a92b922114d0e33a8531062610840588204a4cf00ec88680311f2a012c40a910b0cf242749338428a67f14a43ff526780623e548868815221619e444b88df02fa05940b8817f21de414480d9109020e499c88786592149206e298881aa67b19e48f852e38cf24b8a999c66708ce4aa240ac0311f2a205487d9333088a44244349317a03600c498b8f94a667443440a90fb2666438c99e92f721a94cf6886881521f61a0c0188f95044e47ac865530d807e448a954c03b2551230645188c0902b00c47ca8815008e0124828930d21a9205640a931320354c8611890eea1a3198498c4815902a12e4882806500623e5478a8f11267a4c840118029004a432c7de866908ae107c8b590d10a5e1274905533d80623e54225886922114c8699990e3221a205425c91050e1a00c47ca8073101e22a401f84df091249d633392f890c712fc431525d8d0a497240ad33321c644340188f951f9e4cfc877881522424cf411890d4902b4cfc877934100623e5499990e3008a4434405881500e649d47de80812642406c98990fb0d0608c496a90d4a64349d47de843b2682199c01f823d083a432c244826b013549d621d80311f2a49d487d9313203600dc434910908964c829a0c0311f2a00a411e90caa67b1a1446546f185fa4cf2377c6ef0c721bc299fc0311f2a060c884886902ee406a8e7c031239e3e5298ec685004a4c7299ec66103f54cee3419339804a47c235ec47f0d794cde884933582fe4272999c243266243ba93ac03b24e94cc60188f9502fa4272997c5e922a14ca63428049263b0a8c03991db041d4c5e0b8909ca62700c47ca816102f241447ad9108a61b00c47ca82311eb64c2e877818322114bee220923122094be622b841ca4eb))) (q (q (ReplayFast.packedGroup 6 0x17ac18f53bf8fb24efa9e4c2e3263d4efe1da8191277e17ac78a81ad006e4f0456987a707be182c940862d0f9612642e6851b0a92141e085872b0a0d4f1e3f28cf6a03717ac80d9280a77f2b344bb87e519de0ed42fb87b922a24e949df426584ca0c0a9ddc33b00ce457a4a7c81b0fb2253a9b8c5e926c9253e9d193bb1036073c4a78b4b0f764dc29e2c3b107fd29d61d8910890374e8c40d93a3278a2b3c1da85eb035a4f1c3dc84ef14e94f1e2f584ef26b24a0467a53c583ae33b29e1c87f10a609da9e0c5eb26c94efe67893bd8c2a46429ddc1cf03ae2d129dcc7f910ee0cb29d1d3a317414ede9d788fd03493f3e2f28fcea3f30ed48fc53b5876a044c0d453a391121f945d14b9f876a0ffa4bbc0af229122269d193b5173e2e3c4bb87bb273516b6182886b10e221fc44485ad0a1d4ed63f88ba0a767108c26953b184ae0b0c13c53af8d92177c3d853ad878645429d3c85510da4e9a9d5c1130a194ea627c856f0a814e9e13c837906094e96335928c94eb18bc31886070a56164a3e9ca750fa64e8e3f98ba094eb1f4c53a939aa7431f945d04a758fa62e3c1ef83b314ea4e7e1708400a73b0da41fd539b974a4e663ec8ba0a72f0b74201539589de18ba054c5e90782182c1f291510f961f34369937a813f02a404f539384b20b5406d86fb07d20ae29c8c1fd06294e3e34986ac813f027c010538d8cda107a9c5c305100f201c45a5389a2960cc29c3c0b102054e162f2831ea707182c31653818c0e18b29bfc33126fb21e441d5373877e4dca9bdc69502694de665987e519614dde41a88b4a6eb1fcc5a353738bd63ef29b8c7e516914dbe67b87e519e94db61d982d322094dae0569142a6d31f44568536789de18c2644c75919114d962779232a6c317a49adc6090c594d663e88cf2a6a31ccc39a8c568fa707540e781d726a24d6c3e99358a6bf0f6420047d3a6c21f4c3ec935f168d4d8e3ac83308fa72d146768fbd0bee1f4c677535995f64d642f58caea6c30b849b08fcb19e14d861708fcb16964d7e0568f14a6b7075455b82dd26a2075455b935b159d4d766b281651c1d4d6e7e587d915a54d669a88afb1f7a2adc9aac1d514e94d461d983bf15f72bec0ed81cf171d4d061db9108a0a30f9c82852c58e4e1d3a8a0c1190341448e8a08304a23f04a40d6510f915e142a884c2db220b0f6c20045198a32173287dc5eb25a543be0a08330a1c70ba443f4fcf8c0e3f3a460c8c1091d43561d285d9012a432e08f81a4a0a3035c8ea503185c6100a80dc3df0bd60ed40d780f508013f3e2c3862c9f7b02b40d74f95905a20927afc03f253d3cfe10982b29e2b17ac473481b839e2d1a263c5eb035d130e26184c700ae015479f44c789863d7c0298f408987011c024804b2061026623192c48063018488f40018986206c04c800100623e5478a8f11098e13047de80230052009c865901b0cd2147c20f4fbd9f7a000404c84c521f600c47ca84bb220a11047e780729f7b000404c84c3098a43ec0188f95097644142208fcf103620344059169236647a421490d50c6a08b4113823121c6432c877931900521bc40fd8fbd221e0bec80d80372245130e7e7881b013200c47ca843b08ae11ac87d9109098620344059169236647a4214842721aa18d429c81e900c608b4113823120a2438c86590ef263200a40fd8fbd05f6020c01d911f2035130e21d8fcf00623e54039881b08d644240188f952682130a96cc061020e45ca8e7c68b041d442e8eb93189f9f000404c80311f9e3e5240dc099000200c47ca881b1f9f012c7e7481b813200047e780311f2a473c0118027203600947de92d9219619d48859355061a4d44294881aa6ab4b648658675221643bc3c8910f062614c49a8d34d016f081405b812ea39f00c47ca910b088e19f48e75335a60e0e6a998c0630a494c8e32d8029101a202c8b49121118a07ec95e83a504ae220296cc0311f2a442c96c90fb088e47ae33e91eaa60300a48eb934ea5b302642628000a4cf184c8cb48818cfe012495e821105d20f34153c2a710c22202886c67f0cb61c7c354509d8d1647aa7e7c4c521f53c4e33a846525513c3e43583048a5f19343a74099a4ce443486a80311f2a3f3c0228f0f1e2602647de852f221221a4294910b213a432c01482a100e610ec22693230ffd0a8632d80290cfe0114406880b22d2448446281fb11a64af410882e9074a0a7c15091d190fe214c13c509da21a4354933803f0a5e4424434910b0cfe14a404c8fbd00623e547e780450cea4d3496c841f0912128c87d843b220a47a444a91f123a2207c00180c903ae4272297c031266a3e5204cd267007e14bc88593312246443c04c878f22110266297910b24ce00fc9989123221e19640188f951f9e02040128045000214a420f841b0cea12248658099101a4c04039409980623e54012881722d202640fd819905ee04ba998d10d21aa00c47ca8fcf08764d1c40591b326a2442422a9330a6a314bc3ca910a8a5f00c47ca802524ce443486a8869221214bc87d868b262711148f8452f8cce499c01f92f908fa499c333803f08ae107c29792f90002023c97dc4b70959499e80d80311f2a499c0bb90ee83eb0bec0fa5267a0364bec885931321c6443486a867f00623e540138fcf008a499c039924d11be4d4487d9355220a) (ReplayFast.packedGroup 6 0x11342628ec08dd7172c2dc84ad0d9e09bc03792c907060e5414686eb1003040c54246eb8096123476c80410e264d2c00246cf84de0bec964802307060e5414685cb032216e41c886eb03de078c32f93191082266472384ad0d9e101c025910b08823b8c01f831d1bae0c045858bc90126045400546cf8b9616e425689990cbe4c64422881910e621040f1826f00de008c1c18395051a20048e580fd098a3adc7668719091a1b3a8e5c02303222a1452b8913091a024c01f800b022a375a400c009008a026c24688009c8f1c8c17d49998cbe4c64422881904de008c4cc809b0012442c21d92cc9333197c011848d007e266421d846708ae442c0258eb69333123424491850a4e1c8c6eb81791da920066d784c51d6d1bae17d8195032e45cc1378383072a0a342e585b90dd61c8c25680050e322fc2391c68d24611bae346848d2462001217dc2fb05264b2437587231002235e01a8d3091ab45a443248018e0609bc165886522d207e402080351a7d1c8e01a8d5e8dd70e541c582fb056a0ae414992c90046507ca0786eb0cbe46c4422886705961c4c38187191dfa363476f869309723b24025910b088a087c77846eb807e37240ca819302ee05847238ded0676054a17dd2c9283e503c97d870328360bec69f86eb23963902375d41f28360bec69f92c925f61c0c01186eb22c620041188e4702ee1c8a400cd3f04a60cec6f681610e4700fc6e446eb8cee1a7c3498e491ca2012c32b844725651a0685d807285f70beca0d8383072a0a34964941f25f61c0ca0781910dd600fc69a86811a791bae17d92c9283e4bec357940f0e06197c0fc884510e61b3424688670d96211c16781e3281e4b240118383072a0a342e581910b8200fc3758dd709922c5404987230876115c40a8ed88e4726b40c88b1517d6045403888008dd70e0c1ca828d151213bc3f78bfe8d03066c58a42fba8360e0c1ca828d2592507c97d940f0b7217042e585c711ae008c6b98d310cbe46c4420912105f635d4024925c85f71abc3818d730cbe008c8d8916911b62104a0e8d850d2608c48b18d791ae6078c0098383072200fc3338d6d062a194c17d872313322f0446a86810dd636543b08bcea83b19e43548447089e35ec6c0803f217e35b40b08d6ea82f065c0c99416a83700d49645415853a0b2a97dc035007e357c6f0cde102e238d28e5c29b0d0a012416591cb041d4b260ca819722e64bec1c18395051a06541c58197282a506ca0e92c905695076a078195032e5044a0e94231e0e0a6c9648e70a84750444d08195032e1234a1294231dbe0a6c9648e64a84b06540cb92c922d9508e0ca81970326039427680212843191420e541da82206540cb8d8d05364b246ba540fa83a503c6c4541ba82a4bec1c18395051a172c0ca838b0b72065c256802103d20ad4a0d916d28225074a118d88a83b09ac1378e52a2db45b414e82991ce545b62e585c10b72171c6d1829b22d9506e0cb81932835505697d8383072a0a342e58195071616e40cb81931d2635dc74a8e43282a09d4256802103d20ad472d94110546369ca0dc4e901c94bee1c18395051a172c0ca85b9032e4bec7498d77283e390c13a9415095a506c01054159c8609d40ca819713421234743802103d2191420e846908ce093297dc195032e45cc1c58383072a0a34a0a9421056650740ca819728464bec01054239aea35ac6b9829904da504297dc383072a0a34a0e826f25f6506c1378645122213b420e52fba842505432285cb0b824bec2655421a83a0e0c1ca828d282a172c2dc84bb095a131425d8195032e508413789a1091a45cc7328eb70042001434580570c8a07e420e88410ff710ec3fd5421897606540cb8d7f0e32507c6b9826d13560082a0fc195032e45ca4d0c195032e2684010541d87060e541469415032a065c738802103ce191497d8ec50d1636240f38e5304d600ac322941d083a10ec48891f100fa3572a0ecd8903ce394c13585cb0b7212b4a0dc4e912214bee2e585b928324bec20e541988b2115c126541781de0392a0ac195032e4b22a09c67d23e150460ca819713260082a07c26d1ae506f609f81bc916717bc1de88b2a81b02540d1540b8f561ae635c85cca81307ac0f482b2a80f175c8a05405a28600dc9ef414d8292053401054038ac6159c27e8596a803086412653f586264fd212ec25d05714ffe39e87430ca54ff61f18613029e465a9d1c6490c7e1d3a9aac671261a107c657c0b503612bee2e185bd0ac11f4e9fe93a326aa1f4c57d81d7278232ba8e0c5db0e721ec48e0912ca7fb1f4c9d181d7195e2bec2f59365156d4fee2a485cc995f075465753df8bee4f7a9fcc6150f954fae1d082c127d54fde2fb83c30f714eb62fb93aca7eb19cc10253f38b5214329f8c7310a1d4fbe307843709a54fb665787f119610aee37d82b785760e2415b53eb84ae09e29f4c5eb0c5d4f9e3ab93a8a7cb0fa43e653e3815e450a9f0c5e925014f7e1e181aca7b70f0c9ed9142a7bb1f6465853db894a46229ecc7dd19ed33ce3f48cf2835702bc0d553d78e6a1cdc67153d583de09da9e9c43724554f46273862aa79f0edc8a853cd8586095c363809504f14f2e39887b8a77f0f7c1ff494f8fca1fc4677481b8f724544297c66b0a5e1b7a3e9c94f0fa64e8c40d81d7277d49163249244863f)) (q (ReplayFast.packedGroup 6 0x45b240ac5cb0b8216e42e38e4b1d923af4135934f0cda34ac250803f08321c244228dd30a4e219c76682cb02c21de4149829b1bf63b448618e608ee7507c22d843b04e200246988d5f1a7e1c24135934f108a219ca0a8d330972353c2218d570cda128420c85270f12358a33dc09514fd116ea0f867b04e24a8422d87090ee635cc6c68029096e504c6bd45258cda3c6222dc67b04e24a843ca8009102a0094932852508b63bc4727445b87060e541438191096e116c8b28b4717d602542748cdaa4cb19f4025934b00e6393c92688df0d52195432c8e571cb311942508e0b8a4e106240acd811ae6196c01488151af619f40259264902b12dc6c686790d5242eca14467b84e24a843ca88151b0235fc38f9423283e35cc32d80292852493446f86a90cf219ec6c68e590aa2115495d4815832e06548b9877384e24a843ca94250a4a20543b98ef0902b09c495094250a4a1e5472784551c15149635185cb0b8216e42e38e4b260220540248045008e3b247308dab1bf61494a15c33b04a53bc69808815008a3bc42628db29c17064c3e98e128ee74c0440a8045008e1dcc70584c51b3550a60398047284f1dcc6b75423832a065c8b99422a84b0094a0954239ae635ec9a5c04b2695459625c845b04e20e541c1838b07220ae4548916d0d3e458c47c91650aa20d2c1118369050e2adc1608a82a83b172c2e084c891db015c476541989da1f4aa00c081255d4a86698827100120e540ca8383032e45cc1438d3f04d620546af86b30cda06540cb86df0942354c38f8beb1356103c0105219807e48a278cc4a1251939666ca8e592602205402580451e323b442628dc29cf7486434c86951cf5486678c869d1ce5472e1898132a37f1acc8ee4e7f885e1f4a349ce87068b19b417d427184e21a4c3ca8e8e84e31a4c7478271237e3a2c0048395070616e41a2843b006a351422684471d0e3a0c020803f09420a1c6e684190a4e472c32387b90dc51dce0ca81930aa605521a2c271006a1a4c74782711cfe46fc0118e8b1a8a0d143b980729cff196c0208e428ee720348b4877f1d3e39fc0118041007e390c6e681fb05ee0c043b98e989cff45a401180411c864a840fd4345832a064c0258049008e3a0c72d8df30aa605741a2833b1d3e1e1473f51bf8cda0022138ce8b001234ac1384e47832a065c90c4d2b8cda119417dc4a1083909c63498e8f1a5635dc00481950316065c743802103ce07a43228e431cb600ac32d867f05f6391c35488db11b2237c8b49121249a46c40fd827104ce4a849c691bf08aa3514741933b268e2202950c5290a4e37341808e989c8f191421d844d087e107c6a28e830a4e492c74c87791d3d0bee3498e8f032e065401086a703ce07a4126819308da0bea349c195032e1a4c01092a11d161a4c00486631aee079c721838303220e44434846b1b9a107c2938e99063a0c047238944a54335dc0f38e43005607a434992a100124a0c21d941908de3a0c6a2804b2802506e4058072a80307a472d80570d1606540c991212366494c2158df30a6a057497dc321250d4a860ca819725414b362e585c10d1a1a442644ee38cc611c435646938012198c01a803f1dc611ac3568dcd1a8a064c33b86930d22396c741804902c237cc9668535247e0c84943884f112e10b2966c19503260552964c19305f71f4c70c4009a5920bec7498d771dc601047218275007e373401a8d45004607e44228847103249349668e8f25f63a1c246844d0136002403952fb9d1e390c0fc8847249a351497d91cb1d06012c2238072a39745948e552fb9a8a06540c981612802054c6f952cd8082390c7498d7703f22104890803f1b9a00d46a2819325f64b349188e830d26396c9438161064248fc6f952fb88d635dc7498e4304ea37341c18395051a172c2dc8391095a3a1c8c2848d0a4e3a6418e830117914b367ad91cb82c237ca771c03f1b9a00d46a281791d15391e0cd8e1885f74b2417d88e097df064c588c7d31c65238601a803f1aba37740b88e3291af05e4776480183222fbc08d8b108d9f020404d42fb87060e5414692c90d9e235c13785cb0b7200d417d84ad1aa61bae246880085f70e0c1ca828d25920bec367803511ae09bc0c8803f1a6a34f40cd8a57097603e2367c2fb0d9e23846bd8195032e12dc8b986cf1afe1c644708d7b00de0bec964802307060e541468191281e35cc32f86eb108a219c16784c501fa295c0ed8d7091c31b3c17d92c9004623846b58ee31b0a1a347238445043e3602723c0231dc636140258073101a202c8b491211c8e089c6ba868b24f1391e6b9865f0dd523860118ee31b0a12ec6bf8441009601cc8f8880d0c6a1a2c8b48d75044e1baea0791b11ae51b3e17d92c900461b3c3758e4711c23b8c25d8db49dc7012c3898657088e19f495948e18096101c137802301022384020803f1ca237640f181f9108221140058819022a025a470c7130cae111c33e88e1268d391e25b826f1d821c4c723884b10ca0b2c149803f1ba612ec6d591b71cc205840bb869922c637ec19d8ea29c8f172c0ca85c10b72171c0cb916903f245cc72546eb8d9e09bc03782fb25920e0c1ca828d0b9616e425686eb1c8e123476c8eb7008200140f1934f1082131407e8daf008a472a723c5cb0b7212b4137806f07060e5414688009333) (q (ReplayFast.packedGroup 6 0x196c5f440ff823a4702048c09704e20e541c1838b032e064c66d828701220fcc07f82b501ca06540c881970326205c03d802112d6250c0e78e0b1ae1205e563941081ff0244138881719b626746eb80fe9043172c2e085b90b8e35ec1358e4a87e702444ce8383072a336c1438817012e09c46eb80ff07e62c3c4108e4105363952410c26b10412c3e6ba829b1b1920865f1880087e7385414d8e3481ff172c2e085b90b8e13146bd8e4b1d823884135934f0e3e211443383f3059d02461c1839519b60a1c40b809704e203fc048882104d62c3c4004d739b6a0a6473648219c820a646d0409184e203fc1c58395056626741c18cdb050e06446b98993128609ac0488e491c82368402780cb1042213c93e8e41236e39426b9c801012d2b1e03d8a7e900306540cb880081ff025c0ca819710020e2c1ca82b304e235d46b5829901fe24524cec383072a336c1438817012e09c40048d731bae2672530cac714c20254541499d832a065c01a80211bc22674713826b00fa2442713ce510e3e01f4497499d83261f4c4ce8e0b84d6384a6f0c383072210ec21f843d271a394477485270a5209ac7808dd9063a0c044cb4dd78012025c33192cd23b135ce21185cb0b8235d46b98dd71b0a11bc4d084c89baf10fc6e9d2e1221936662e5842323cd336e04b8197032a079c019802097d70e541c581970326039426282b4902f205c0ca81971c4e45cc6bf809704e20e540ca8383032e0a1c002826b00f600845f1c191032625a40e7893e902f06540cb91731afe025c1388395032a0e0c0cb8287000a09ac4888801806a008209cc4232839025e09c88011aa6205c75b804b17c609c46bf809719b6172c2e084c91b324a14732822717d600126ccc139102e09c404b8cdb00122f9621d89a097c706540cb91730ee52006400848904e2025c09c881719b600242e58395032a0e0c2e0819722e60a1c6eb4801832a065c4008be322e634fa5f1c801102e04e42e585c109920e0c1ca81ef050e34c4138826b0012025c09c881719b6198c0ca81970d1a4ad4356840f00422c3e39089aa9343198c8d54801801209c404b8139102e336c3318801087611044d091ab1d9126862e585c1243520061388139012e205c66d88011af606540cb89a122e635ca4d0c04b0012198c1388395070607bc014828700e6202c40791b3115236cc6c692b51bc247a46ba48019b3209c47058383072a07bc1438817161e26845f1803f082620047788dd2961f0e0c1ca81ef050e04e40ca8197161e00840818910961f0e0c1ca81ef050e09c440b8191007e103c20b8b0f17ca3bc408d8dd29de300940258bea9c1709c409c8097102e336c00485cb072a0e0c2e085b90b8e507c1438e4b00960094331933b00e6395440592b52366382a6d9c70d09bd36666cc880b236609c413582630272002404b881719b6198c6d9933b283e395495a8e0b9bc247a47204de18d1a06540cb81e90042103c3564dd7a56a13226d9c26b032a065c8b98e489b3309c41358139012e205c66d93170096012473082271c91336e6c28d591db23b040258441004a06540cb91731ca22fae948910a902f025c40b927d1ab2065c0ca81e9004200fc6ec81611c0a42fc0bc8ee8961701cc8ed925c902f2fac3489289001104e65858097102e09c46c281391dfa0e540ca83830716065c25c82b91b6a0a748b982871ca209ac07c8a7e9617025c40b8b0b1d81302e0ca8191007a0c340954b0b812e205c6ac81391dfa302c0f4868304e236140128009072a06541c181970cda45cc2508021050e00fc5858cdb26263ba266dc4651c152c2e6ec8e5104d6078c0258407004a0e0c0c883911e020c74330830126322f2458581151082024c0054c0b902e2fae0ca819722e60932537cd751ce63984a008da2902f065c0ca8383072a205c8b98286932326444ca8a8105862b024cac2c1058a2a224c8ca7f152e0b1c5474817902e0022432c68323e1205e33184a10dbe191c918409ba34e026a3b9c029004a35ca09cc0090272149222dc03d27e907fe02591cd252504e61c18395050e065c0ca81e703fd025e0048395032a0e0c0cb8097027245cc14385248273002404b86b308b610ec1388395032a0e0c1c885c7032e19b48b98287027234c469f8d5304d600ac9a7843f089221146a78d5710321a5c26292bb1a6603f42a886cf1222122432984190dc61cec397413987060e540cb819508b645cc1438097087609c40c9844f089a111c76a8d7f1f5a001475b81e304d64d3c26292bb108203f46d78553122629bc0408045027237fa04bc195032e45cc04b845b04e2065c0c987731a62357c69f870904d64d3c4228867282a0b2c6998293020603923b9c195032e113c22684471daa35fc76f80051d6e1c24135934f108a219c165829b1cca07a485f80211bfe00fc08bc1611bad025e22d843b04e200241ca8383283e0a1c3b9844f088e025c6c08d7b09423d7c6b68161284d025e40a809709423d7c6f0409789721c2404b8e4f022e36ca04bc70909720e0c1c8866d1a56128401f84190a4e0c7404b8dc91b32045e135934f11aa505204bc709072a0e2c25c82b90322025c1358da1053a2c6c04a81191815025e384802510ca205c8b4934f1b420204022829d012e26444ca8bc1022e1ff2432c86502c250541658d9b217e) (ReplayFast.packedGroup 6 0xa40228bf119b639c40f28073054205725f8c20b17e1336e0ca819703d201ac0104bf18b82172c26a84ca97d30a2406042d1a3ae46c2105c2d101f236241058e9301d213545f480631ce23b1426a820b1d2603e46c480e917d201646ae84410c7642747294be98b9617040cb819301ca0ab426442d181f236241058e9301d22fc40cb819300ca0b44072420b8c7603e46c48395032a0e0c0cb82bf05122fc40738d5d1c662fa40328cdb004207a47388d31041605947044d31809218ec729802903261f4c0398457249a3be446f910c99b703e401d8d8897d303e46c48195032e3b145f48e7103d2018c01d802097d303e46c483950c760e0c15f828917d22fc60c88197007602e25f4c63b1ca603e46c480e71aba2f9601488d388824a1231dc195032e45cc4698e0900b618ec6ae8e93046a2f9471948d391a613542e585c1099601643fecd5d02ca38ca31dc8d31d8a1ff431d8e7100c24ab46dc48d380d2019402f8d5d008636e470487fd0c7639c407c8d8900722fa477c816b1d5a08d4749829911a61c7c426884f10ce4934165807304c6009c911830d1bb92fa67048db91ce20e541c5839108ae08e411e8e9305663ab41a38299064630523fec7fd03c9200643481611bb91ff6a0f805f1d8a10fc11f8ef88c7713542e585c1235a03e46c4803903ce04160ca8197004103e604781051b721ff440080f91ce2018c110800881f31ff431d8d5d020a36e40478be91df203e411c800881f3018411e80f897d318ec6ae8025009201cc40591b322421ff40828db9032a065c33f821122e601940308ec50dda38223fec63b1aba00940828d2d0316394c3fe8ef9089a196c5f48e7100924ae4039930126452fa631d8d5d020a36e40478063001238cc1148be582fa3ab23fec1051b72023c3fe8e71045a018c04847fd8ffa200631d81e583ca35723fec63b1aba0124012819300e6202c8d98b1108ae47a47624689809201ca31dc1051b7213542e585b9011e12b42e0805917ca0024156863b099104160828d5d018a13542e585b9011e12b42e084cb0c77017c01a880108b25082082c0c509aa172c04785c1020a18ec8d480908c7718ec7568105004a06540c881e5044208b49a38e531df2203432d916903f61bc48d182f71e16377401f8531026518ee114810583ca4d1c8ed810483cb11042268ec502bb49f477c410581020114738815d1c1207940129347101a202c8d980c723d20a647628e930d12084491d863b1df21ff40828ddd09aa172c2dc808f095a199c01f92f88d1300941918ead04863be411a8e530e362fa20aece71008a082c9a3880b236647a4762868922420844190815c8d1319fc3448ef91e22115c0b3420b888211342258ec51df23d6c776415d901646cc0ca819323d23b14034815d1cfe38ca0a1c2a30d0a460a063c1e5103a4484107820b018e18ec0a1800a97d3113433f934897cb065c0c98059253600224ccc44113312f8e32b86a8961f29e40e78a66958f3a3c2238e82933b113432d92b88dd715e409f8e008d5b4d3c1f8c8d50595087e220933a81f338240b58eac812f02446a280971a66018c1c1839501f20a340218d5d1a6209bc10f84bb1a62357413785cb0b72354c2568719091a2fc210fcd411a8a357c0fac703069903e607c8091012e34cc0328d4f00c6350434580611a72351402183950716198c10f83f11abe0ad414d870d03ea354c34786ad1dc610ec6ab925d24c2494a1f8c6b301f21a343318091012e34cc0308d3900c635040328d4f00320e541c185b907e208f414386dd0d5a10ec46481351acd0fc60308d3900c635040328d4f1a920c8c5f28476843f03e404880971a6601946a780631a821a2c0308d391a62351402185c107160e442e386eb04d634fc11e8d49068e0c8c1f8821f1aae157c29c8c9a87e335046a28d5f05360fc47f646eb8122025c69980611a72018c6a080651a9e351402185c10b8e0d346af821f1aae157c29c80d515cd087e07c89a10876087a1a6c29b20aa497210fc0f90122025c69980611a72018c6a080651a9e23246b3868f043d03e604880971a6601946a780631a821a2c0308d391a62351400c8d5901f20a6c6af834d1aa610fc4648d670d2a1bac35992571ac6196499546eb869a354c6a28d310b960e541c185b9051a3574256826f0dd50d3604880971a66018c6a08d451a6203e414d84bb1abd03e669980631a8a356407c825083eb34e46a08d4f0b820e2c1c885c71ace0d342b3853b0656305a07ccd3300c6350402180651a9e1a2c107884d10ce07d46ae884b22d24d3c69f866f00c234e400680f904c608141868d3502be34f207ccd3300c6350402180651a9e1a2c107884d10ce1c7416540978122025c6a780691a7235140358d4105320e2c0628395056603e20fac26f0e260b2a04bc097133a355c2038d31010207d411182271a921e5c6ac41f58122019c69c8d311a8a010c0068d3f03ea34d453bc195032249aa0fac02b04d6078c082800b10824d3c0fa8d590462352207cc0c5032603e469e81b514e12676062809101f234f44ce8067012f025c6a0499d8ad2108c2e085c7032634e42af81b50a7229da04bc0911a8a1a2c698808100864b52048c009012e0bec048481787f626421f9c04f25a90bee336803508d20bea048c097012207a44004271a69e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c6bb8d7b1ade032c6c68d6d11da05ac32c8d79218a3642147c67f0122010c039880b22424af4147829b23e23a0a147c67f23e23b2210dc09100863a3c6c28e6d1dfa00945854217812200342928217102a3b0210bc447051d032603684bb012201b403180f9042e03247608d851cda009494240c981f201b410b809100c2010c00680c9109e493444b8073004a009c6bd8d6f1ada29dc33e92531b01032607c806d042e0024359809100c2018c0218019070616e4064867d23e210a401288950cda35dc6bf80cb11521c7c34a813525ea137a064c0f900da085c00486b30122018403180430032172c2e085b90b8e3a0c6bd8e611bf64c049288e4b1da219bc34a80c90ca5085e4cc8ed9088e3ada065cd851ade35d46ca8447119103267608d7b1cc237ec75b8025089a01cc405912124a23b443c487251d9901b607c80910086002410d866f00da3b047418dab1af6020414793471016448440e91b71cc2019c6fd80c901960a4c14e8ec90d661a648ee82170d66010c2e585c10b8e4914265889314de1b6c2b384e909ca4b3a449c6b3003220861c185b9026a1bc62e0838b0f950a3e2268eb708761bc2036c091008601b4223867d1042019c99c867d088e35ac449828e9043111c0488043104200946bb8d6b226e35d2410c67d25fd01b60488043001a00247478d851b6a009440a8073101644840368e0500ce39b434588ca80db00247478db51b0a0244006881528023bf43598043004a01cc405881d2366020410d866f01f2006403783830b7204dc463806d1e061a648ee8821052604d4537c6b30b96170437e86db099613943b0875f09d24b3c06448218012003440a8043004a01cc405881d2531086e07c8091008600243b9852500e620348b4821b1d823a0c41088c51c91086e3b9800901f21494a09809100de093410d806700861dcc00480f90a4a01cc40591b300323a3c7288d851b6a38148859401118e198477e8f0312434b747804525a3c202440068ac70a4a111c40ac92108823b62292c43b1d8235ec226844f1d6e149440a4921888e11146958ee891c336841548e5491af2b1c7418e8f267a3a5207cc09100de01ac07c824c9003114c1a247fd8d0a497410782a31b4d03e600480f9022f114c37840f980de0244035825100d200343fe80f908760024400844d089e37fc9c68ed50a52045a400ce05181605846ec40f980ca01a40358043100236147028db51cda35cc07c4801808601ac0348065018e172c2e08801099d031e6d78dff1afe3994147802501020a64063480180320024359866f0d2e194c032806900d6010c38f88011b46366c6b5867f004a01cc405924d2242237c92886a91b8619643928dbe900301a4035828f101644848db8def02ca3852147d347051d1ff6048806500d601a400c80091cb6369c7478d771be63a1c33f8025089a4ca49a38e951016493435986972242237c9288e9f24ae3a6432c93568de312848b5463b9cca0a646d7439189ca132a15eca6f1cb50aae3c78e56851f35c40b28d6e845b12948fa40ed81ce03b4048420b870616e437086df0cd61ee20f2c05925d5057621d807281e314c48e5400982ba377401f80f11dba00242338ef908ca3bb40f2878f1e1507960ae8ddd01e23b7400484671df211947768195032214c409983110f363ab20aec0f11dba00242348d5d08ca235a004c00917de05746dc806500b201840f2415d841639c45f78009001a03c476e839507060e2c1c880c5045a382402d80691aba3b1422384451df23bb4999886924da377478582ab1ca60a3c18e815d0602090c74982b30532503c5e042ab90d24ccc1ca8383072208e411e828d0632488a116c22d1c6606d40788edd028636240c8819314aa066c6ee8009001a29dc0b48eec845b002403a87fc84172fbc004806b00ba019c0f2cec51aba382422384451df2200477640f9804a4d1c04080c7818e202a004c20b01f23be40788edd032a065c4708021045a002477681e5096e3b14221892083cb36e40f48e71072a0e2c1554009857a35740f2800904823ab407c8ef924aa1e44785422d857a35740f28009041623841208ead01f23be40cb819522e6394c01081e91ce219fc6c4802b01e23b7425c94171d8a0a4c02b822d041e110c4258eed22d249543788f0a857b03e477c8197032a238401081e91ce219fc10581e5001203c476e8049057a36e425c8ec5088e08b215ec197032a238401081e91ce2082c07c8ef901e23b741ca838b018a24842238ec5096e0aae78382bd05462452116c1970326039414982ab0852449c738420b83ca00240788edd01ee3574719820b007e05c46ee420b832a065c010864509d210720f2c0f11dba0e540ca83830322065c0f280f522e600ec2518be883cb03c476e81438076128c8fa40f981e23b7499980f11dba362400481e51d8a12e425b8db91e0e020407c8d5d008a08b40a18e7083cb064c588800903ca35742228eed10d2090c0ae41e581e203e476e415d9bba05dc75640f9872a0e0c0c88197047e0914048828901e600bc05c40f18b96170426a820b0996057407c8d890076082c6dc8395032a06441c581970326336c02f8e71004203c474982b30532250c4b581cf1c6503c607c8d890076057422c805f01e201fa0aec0f91b1200ec1058db90c76394c696818b1aba) (ReplayFast.packedGroup 6 0x115409c40c7800600240638133018e002406581e505f60022063c46d018d085e006802f0121062e02b85248193015c47540c7818e000c0048191032e025c064803b0956062a0ffc63b1d0d03266ac8d4f0cfa07a421d8009032a06440cb866d007612ac01084210182010c2948263050a34d469f802d0191031e23580090cc64e3c00489a100060e541c582b5018e03e409c805922da07fc10b8075072a0e0c53f823f050d085e1c1838b04c601d4123881683ff002407c800d02725074079822c8273000c0048133a516025a07cc00901974a2c04840c78b9617046a282ab00db172c2e0805909a5000e0048003018e10ec4d0806d103e5072036c06d018f0024001881d068a032c07c80c700124a2c710800308d605fc75e40cb9196031e09c881d019603e404880c70266010c00c80090006198c6bd802500e6202c89092eb00c6398492e8ec90d661a3436d839103fd04e640e80cb01f2024406381330012000c33192f8818f010c75b8cdb00d2019406341338912000c09c927d0122010c07c80cb000600246bd89a1004a01cc40788a9026504e62448091008603e4065800308ae11ac6bd8ebd004a01cc40788a90e424d4a099cdb31d9103e640e8003032a064407c8025004e04e43b98d6d10d208f46c08d79057a04cc1898216857b000c09c80f9004a009c6b688691b021dcc11e8d790a62085e3c98d908273002400180f9005204e4945846b1c9e05fc7094139801220740c88197042d03e640e800300120d1409c82bd0012000c33186b301f212ac36d4427832e064c158806301c903e640e82bd0012000c0258073101a45a421184270cc606440cb928523e218d407c80090d66098c14291b123ba3902213c68d0d6619447238391134207fc276822c87231acc41042bd81220024001842308be0af41c8806100c6012c039880b2366012c94284271bde14e42358e6887230244331868d0d66172c1ca85c107160e4415986fd0996139444986da8723172c2e0822723c20e4495a42bd809601cc40591b32242032c00184dd057a47c431a86831b1a442c11388e089bb024403184dc88bf002400189a103261f4c025807310164484065866308be4e3c15ec423057a45b48e7445f809601cc40591210122018c22f44dda50a205222fce3524ba38520ffc5cb0b82231c37e40cb80121ff4001846b103e3a1c004881d08be3a0c349804b0006198c1c185b91d16032c0488d770032009499d807303fe3a544078e9f0d661a3445481350c3e1b6c24484dc918f038426540cb8012207422f8e830d26012c0c88197019612ac0608263050a390c039880d22d24a448d8481f801220741a280028ffb207422f8e830d264b221a2c46706891a4e21d84410d25117e22f843b118e01946d3881d19b6396c02480030012268474a87fd0546213440f929d253235da22fc8c700ca369c40e8cdb1cb60124001800911ae3a2c22f89a11d2a4c743fe8d77109e032c99048d7918e01a40b68df29197000c94e8008918f000c004929d01212076006803b012120564328e728c6f17041c587cc8a4b1a2c95542ab89a60e541c582b50122065c0c9941d01d60392154c11d0236296a036c00308761a449418008800700240368003054310ec9454003800601b47478009032a06440cb866d007612ac9458421018247d413182851ca200a41508e6d03d2336c0108ec10086018c03380731b6a3814406880b22d246cc8d882a9118e198477e8f031cf62482150c02900de0124039880d101645a489091b124ba18d43308efd11963c046da852701d6131423c428f8076336a10dc66d2689000e036803b00da0024255800319b601b403780090322065c0c5c0c1050a0932001c06d00de002400186b30316086c0118029004e0a3c26a84ab0322065c06082851b9219b494584210a5211e2147c06f001206440cb84ab01820a147268dc90cda108469585310556393a10dc21b0076504c0048191032e3adc252822d01d603046d58263050a011472480731086231210dc03b04362034039804b009201140238dab1cc237ec9988e21067605f4751421ba2d2135403780090b9606442e085b90b8e065c33684ab2516108406084790a4e098c14288c51c96395c025867d0cb201cc85d92fc84171c7c9a5418b80123a0c02580cb00e620348b4818b0956082a0c5c00904c60a144628e42819706440cb80ca819323148da8428800701b406481e90316000ca098ec90cf21c240048195032e00ec01082a100864d22001c1e9001206540cb8023000600a410d82a1255e0a3c03180208543172c0c885c10b72171c0cb82171c95086e0c8819704350a3e0c88197042e36820c5c06d001206440cb88d70197008c0c540c980da00240c88197019219fc0658e83051e47c40c5c029042e390a065c0c90cfe01b40658ec903160a3e01191f08317032c6978049011e00240c58191032e0a3c252822d018203ac1428dbb1caa00a41508072851f032c76480090322065c76f871f2696086e72a8217850a03e625580c0819719fc024829b0e1218dc92e40c980da01bc0048191032e396c7308e7300961c249a58e410cde0a1401c8251040a030418784a51cee399432c92e280db002404880f900da018c0648217019635d4730933b1ce5032e048806d00c6032400480f9042e086c030828f004a)) (q (ReplayFast.packedGroup 6 0x1d6c27c856f028a15026ccc8351b310f561e983d5177534f63ee8d3c9b031a346c049999332465a6ffc75b1bf713e42b5c6030ad536ae3798daa83133e540c44dc38bba370a6f7d20d001a47da6f0d3df06224fda6eec11b198137666df8cce9baf17741d18dc3823606826dfc7d919a536ee22f937b018536e61b593969b6b046c8964daf8c2a1f343e586f311d936ae37b93fe9b4f0ee43a186d70f6d368e1d791289b4313e42b54d9f8c224f926cdc2eb068d366647f87b09b2b465c030911c9b2341747e282a320e1363606f81c49b1311f42694d8580b6054a6c0c68f0f9d35fe2178d7b8c1e13226bcc7e5176d35de347876c9aeb003c0724d73a6ee44b26b8c875105535be34a92450ed935b63ec8d269ad722b44124d67802205626b1c2dd2229357e10c83489abb04f41984d57826e465a47cc5f111f1354e302919a9a9f1d9c3e74d4981be44726a2d13103393506307806a86530ca42d281c09a6b1fa469a4d3f8eaa42aa69ec7f31a4934e63f98b629a6b1fcc6914d33885e1332698c1ed161523f647e833484b71eac12d839a8653063c88b885d065221fa06fc0df243934be8ac8c24995f04946574d2da7d6336e42b8830993318543e64c0b8e920c625f8c121024a00825f7c14d232d2fae0a0818497d30e3c1c0839515252f8e1c78381062d2f068cb912f02b12e2e64c813f17152c46177872e947b28f43294b0b85da0082194c2a5065206ea476c76511d92b2e0908020958f11fc2408260952306b454881ae952744d4976839a952300dc05e4a7f835e06b401b920894ef07f412646438c8618fc3b84a71a2320fd2537c03b0841296e00d81588e571cac32949bb8c2a1f1a4d0c7e5199d266609b83309307022413049218c320fac3e748f9825206c237cc6f90ca523b63b086528c4317c431048eb87c60e6a3c9c3bb0f2523860a28603037d235e1dd81ac9197183c26740b7806e02da03ac43f00e9231e33f8be28b3b16749f94893887e4b8a448c67d25f91b9600786e48b8f19c42e3466187ba4e7a24dc5fb0935025e330809681ff0ea407f485183ba501a0dec60303791e8e1d39140897f012425f4337821a0cda2a7c03b0a9d013e02792788d631e8c3584821875618ea40fc6090b810cd61d783348667179c199481d876e4efa40bc05b242d20561d693ae8ffb0efc7de47938be2447a3b9c5e927051c1603490be8dd70f748ea43098322224210bc66f042d0426184810881f319c407c46db876e4cba349c46f25ad01ae03588f88d070104911463b8bc2503231ac5e122625032310c1ad035e020c093461f8bb6046c1d781a08b97182c38245c7883217d49aa45c18bce4f422b5d18f037d14e61c4837d05be0a22292c7d307d6109a26ec603027e06fa268c617094f036488e449b8ad644aa231c3e11e7d117e30c83eb0f95109e88e87d287230e3c1bf81fd05110cd62f181a2866711f427384ac80c7018c90242bd89ce18ba155c03f0a3e4e32150c5f5035d0a3e1ef8ab6845b1b648c4421b87d64b0a10bc039050a08120ffc47d0b9a127c26741e58936129c2e641438cd646fa099c33506ea0cca084c1092611041602492bc81f300fc97440998132183c23186670aca4b5c2f684fd09a103b62f6847d2415032e02d9174818f073c0eb8a66812f0c040fd40798cda396203ac05725c501b611a83188087474c107400989421b6a001c009000601b404b807900864a746a7404380ea010c6cc407980da000c03a80c7012e002403c8479251501e6001806d00ea354c6ac8d450e3e010c6998097001206440cb807919b6350414c91b7109a12ac43380c104c60b2a03cc03b012d01d6001806d00860e2c03c940900ea025c01d810480f3000c03680972666000c0368043012e002403c80cb0436353a065c5cb0b824eca03cc00300da356403c8075012e002425280c71aae17041c586b30d321bf48b1878f1ac619ac946828504a60cf43e54079800601b40218d33018e355c6a280091a82013c03c8d4f0196356422191368197000c0369333012d01e610d809680eb000c036809700120a840368003012e0024006822d1a7a064ca0c4043800601b404b800900ea003402180eb0459010e001806d00ea01946a780c71aae018469c80631a821a2c2e085c70abe010c6a28d53087a4bdc98d88c91abe22646b388510d2a4a1c19091670f16358a03ac0c7000601b46ab8097032601d490682930196354c03c8d4117d6353c21e818a80f3032c03a842700f1032e03a800300da050c04b407980da000c04b85cb0b820a3c2644075818e000c0368d57012e17042dc80eb1aa634f43158621032a06440cb8193007600844ac81cf130501b6036807500b203b203ac00900da01e403a843b019501e60368217032a065c03a807d0042064c3e98e191b3e0e2c0f4940913760a6470a406d842e00240368091095647d2036c079018e00241ca85c10716171c0f2809100be017402c805b0566157c03680f903fe3a3c7418df31d1604cc56541ff818e0794048838b00ba0e5402c82b301f201b402f85c10b8e016c2af8009032635cc099930f1bde0a646cd413385f607fc21f84491d7903e602f85c10b8e016c2af819315222a4c3758a7080db079404880091342017c03640c78266031c02f846101f107969458008827302c436d4133818e) (q (ReplayFast.packedGroup 6 0x6d425382e3053e18541ef87cb22b23b448a38278907b1cdc7e542798eaa266413c8b65194230dc1e681cf1aba2ee443d8599107a466a13cc7550fca09e2639cd5d05d2442c43b4bb99f7a35724cccd79177118ce2bd813f065b395426e427996c62edc61a83d3039e09e464f82e91aba21dc416886d1e020edc8e94279839e46749af8d1b076e13744088f00836b0a7c30a91910dee1bcc8ac8aa315da2a541968aaf13320d541968aaf154624ac1ef87cb23221b9c0da83b5236a31ca0daca7912561d545338633074e2a1c12b82c3036a2bbc1db81350be617bc56a8add012a1b1c13c90d4836b0b0c12b83a7031e0f34174879f0bc61b1443f837b054e4f0c41588f710f2438c1988301036a44a24ccc32d155e2a8c1aa89991adb46a487749999546299c1d39159152a18548c886f30dee0cb455783cd05d224ac1ef87cb0eaa1f9457783b7026a17bc56e811f0e6e0c144cc886a98e71f94577432d86d21f9440e8aee853f31cc8e584a7053e0cb44bb8d6d27ee03e49ef432d865a2eec0e78b66865b382c0e78e08853f47348eb834f06d2472c2538ea31776328c174829f16ce06441da8401071a35b42fb93f7275a4dac8618d1d1d5a0ada14fcca305d244340c7813d074e3b341db91d9222e21d48cd81bb065a169443f8255053e30e41ed8ed49d47475c1a783692396129c751512787a2449a253c61707ba129a8ecc82b10d6474a8ebd1cd0805474e1d381190f460c142e793caa39f445c43a887f03760a7c19651cd85c6472e57887d915d94706174910aa37714ec8164bb1876a4e725c5cbb1171546d62fb8134a2570f3c89551ad87be460a8b2c3df27f119ce339874a9a2745946898c70a2cb1cd48b242f586d20dac17a4f5b9eb6194a6bac0591aea01fa00dc01b05e24cd2730c3eb03221e9c1e191351cc11cb619f836c86870d0c3964cdb86c2336a8d5c70f1f0d46a622f83b524260fac30c9197067e434c06181910f4e1cb41cd82dd0111469e00d801701c91cae39585cca31f046c632518b8c2a12dc8c84e5b83261e9c89a8e5a9d8342b43ca90ae8e5b043439682f4856f0f3c76040e181c20ada865c3a70bba432a6abc6171aad460e1b593c497df184c5f7517180ce45828b6c3dd260539c61e88e7096af04645ab51658e663192861c66b218545160479142a187183c861874f0c9a1c9c23e86dea283099c1815123a246438a14ac295065944ee34d91baa26f04748965127a24e354a895c83b10f23572893c83b10f2447e3ac8d5ca21b0f3c1eb8ca2a217095c1d287f8a1df0ed49034d5d85d20d4c6ae447388e649ca871c3a90f61017631f866f00b943162d2919a9d471f646378bb7193e3a8c17483d70eb204f49bf50c3a41603b424186dea17f0d4c18250bba7be50140984085a75a4fdc1e187a503220f74909914327be10041b4810905ae0b7404242f987b20da41ff427790aa1fe417c827690bb185c0c891350bea0c2423e912f10b91ca639486f8a0bb0f041cd5055897649a2087c10f0b993f2e1d38f0b1d893d6e00e801901c91f3e1f286151eb61bcc3e74dbb87d61e9c0c991351b764542319c3b30c653f161a983309b771b4c6dd4fbd90ee20b43d14d138e6e344a77ec3df1df93eb61e690e29f2b0ecc16e8fca97d715ec5f54f5fa28a1e8a7adc6150ca623b437b87ce9e7f3f7491f92289e3316c49534f1187a239c43ae814123f93c061d38f011a4508b61e0822c9ce318047384b57823a2d5a4ccc87513313c2e08f8ebc9e0f04bc08d8fdc9e070ecc16e935e9e0304648944efd87661002766c119074e349c7669145225135b68c58d6c9df304fc0c24ef18fe62eda156c0c3055a434a776c2d707b64e72774c7250ed93b8e2f787b89a9f0f946a74edf823e1cdc1824edd8d22194a66dc36318a118ee9d88cdb0c7531ce63787d918e53b661db83fe9adb35b46914ed5879e21d488b832d0376081c06282b29ca7394c41742af855a0b92044c2af01113b461b484029d9b328c174873502320c12764c2f107350a961e982a49d8b0e9c2ee811f034123861e788e09d830514301833126fa06fa130c01504c13af68a283049b33178c1d78d9906693ade00e801301753ab63ac875b1a393a8e6a98d2480db01b418e46f98dea1be26b3ce931ace02f274fc14b04353a6635a84d29d2b00340964e93802a003405e4e8f8c0a0f5c0df4e8b877a1d142f787bc9b130d6c6c44e8787623a0e1b283fe9b130d8c64044e5899e362427281669cff0f1c1fa4bb1828204f45d84e7b8c9a191c3b84e778906482a739c66f0db939c63ae87c29cdb052c0a38020934334d44d04e698bda45c2044c089260d39962c08d0c9cc317dc9d68dbb0d66030a72dc5f323121b446dd4caf8bea0eec6574e598e4a44ec3a44e578eb643ba6a4c5050b99217630b8d48854b445c42e81bb054a04dc10383469cab20ec729c82703092b2e3c983bb032217d418486e51596235a728c3150ce60c624d0c9a119a123ae17588ea9c9f1f645dd4e4d8fb23002725c827030a392608993de9b43180c2b88da09c8f467468d424b8bbe1b0c3d8405d8496094c02e9162810b02141cd427999b609e2720c3df2789376669e8dd89c6b483400692209c67177408d85810a29389e1ee911c9c2b1a6c3b64e0b8fb22eda704c7d916c538166d593bc9c03) (ReplayFast.packedGroup 6 0xe34230926d1c2d08261048677259d082611282370476062c72e91210f521e9c1048425236e08441908da51b961a6c2ad87749b9746cc890925d04220c846e587a90f4e4a743ba869523d23b2a94ec5350aaa10ac8d3c79b1d7d372e3d487a71d621a543ba85350ab610ac7524da58316448492e823b1b4a36a475884c525be3a926d2c18b224249748d991ed1b8a3c6c26291e91da510961048225031646cc21284291cc51096112823b1cbe238c95c420984121094471c69b259d10961048225046e08ec0c58e5d2242109402b88e30536369476548e380ae1174106832111c606040b98ebf1baa15540654da58d2a4b3a212c2250476117411b818b1cba4a7446e8867236600cc1cb838d03ce398c0288da5084a0a4c15a88e307de0b3438f92cc884b372c73180511b4a016c47184250fa601fc0678e6c884b01446d2805b00fa4b0c8d3842502a94b0e0288da5028e037a6e5ce6308ba372c4714209844a08ec104845d25864ae26e5c1731b96032c212c53508494b0e02b92bd8f0a3b4a471ce2500ae385a22ecea500ae397a213ce6700ae3ae2104c22504764b0c104838d07260d2447988e311e6109c74b8eb4884f23cc192879b1ded08269618225046e08ec0c58e5d253a237443391210412109c8db8dc5064a36a2213c5bf071a397c95e8e6708ba109c70b52bd8e3e0b341f78e168413082495e52c3844a08ec11b818b1cba448496192bd236e37143c28da8a5870e4c1c6822504760d240c5912125aa08349618e5ea5ab089411b823b0316397496a8e7d0536131478d52d587260e34112823b069223cc74b52c391e639ac0c08e169d2f1e143c18ea89cbb448474b8e5c91e711842a988f29d2f3a048178df70f4e1e14750879b1d1a492c2aa8e8525f61dba0c5c23b046e08fc0c58e911d021e4474d879b24aa3a32383c7071d0a1a5c74b418b91b208ec112823f071a0e4c94e8eab1cde4b0c761805703161d5446491ed0692381c427889723ca14d40658ddb1d5605cc718418b847e089411d88d9253a4b0c76192d5031639ba96ac23f1e0a4b0c76182251cde1ea43d3829b1dfe11dc1909138a59f1eac3d481e70cea194a961c23f044a08ec11b8c14a54f0a642628db6982b39bc75587ab072e17243d483990b7e0e342db839303ce19d422c913b0ca63c141a48697064a0ad477f829b18294a763d585c9073216fc2db81e7253a19d489d92a6a53b4b0c94e52cd8976399a964c67d0cfe398a961c7ab0f52079c33a86530d2a4a9a95ece5f25731e1473e52a7a54e4ad63cd87831d694a9e9538ea91d6a4954957c7791d654a9e3c892a725571e1477b52a7a4aa1e1478e529da53a3a943c8879b1d9e495475f529da53a1e5c758529d8cfa1c24354865925ee4a72950ceaf05f63a9a777ceef05f63b5a94ece5f1cf21e6c92a8e6aa5370edc3dc529984da46c246ad1b111aa0b3a948d29115e61b2456b52918d8e1b1456c528d876a06a2944c68d0d320932216c0550a7610b2021c67f00854a0e1e5839f05d20fd4638888aa4f3046c7298dc2a4db465c3e9526b8c1a0f748cb516f827a466c1a98e54903311f48b746cf809e1b3c40c884ca4cb00a403951e58d164792930c3eb232d48ee5fb86c919f53a5600b8e94a463067c8a78624a4530edc3db4bef87ba2fba88dc5e50b0e446a408cda3102206fa911c7a31022137290ec4eb2349486e3f88a68a4271f6c53646bd8da21af2906c6d50e821ef2903c3a7034138063018e008dcb064437248f9874623e28f9c1d523e5025e01680968cc30ecc3304851874e21421cac39500061afc1c1828c903717a440d5205874a4e9a148c061052123d602b88f48c6b0eac31a51fd81b204028fbc55323c12ed618b930d062923e61d588f88bfb17f42ff85fb176947d63388420a3e70f2c26e51e78b7e17242674e5b8c1e157a2ddc5bb1cb547860348438a3b71a7c3294a6f895629ba8ecc63f0871475e1c3837d062d46a60f391a8a3a717dc3de51cf8b7e172426448f9875e2f82291c3bb11f1031e30d80c685df0bbc29148eb832623aa8e6cbf10359472e1d181a2a35307ac1445129a1c6106a826c75b209943f608d8184818f031c0ee8a54a1e3075c53e50e38776049401d81a89a630eec6988319062e079c5f840ab81560082861c6450c9e1b8a39fc747062d148e39f91f281cb003c00680e48a33148c28c50618c2a24841f58167232d3e0e87890fd088e3e0a57cc1d703c2077457c4fcb8cda1062537c66d14dd20de41b81be9f7b1e9c17592e69e0307840ee8a5e9dab04fc8124ed1a22e466a585c3bb032244d4585839a9d9b0a7414c90608c93192431f8748854302bc1504ea383ae07845394e5b8b86134a728c3190e4a302e7288c0a9c1717ec29e4e0986b62aaa52dc01514b535e62f887fc994320444704c7187a6063c8e74c3787d6396a5dcc3e309a12e0606c90d28c770254363863a93330f7c4cc432d823204fc2bd83d306592d961e984dc93330ecc9cf429fa7ee4e949d64279869e0ffa0dac29f07be06d4171915504f20d3c2014279836a129c171829f0c2a0f7c3e5875523221bdc379915904f231bc4e98b81181a2c940e783d316ca310409e8999076e04d42f78c6502360dc62c081851046209443a882d06620dc46e14999933231ba5b2d35f076e26663f28c7084f3)))) (q (q (ReplayFast.packedGroup 6 0xc9a11bd2cf0066352c21182371d5608e434786ab0d1a3a0475a92e507de213c44b92931d52149c3bb8eb2846f00cc6a58e5f00921a8c2238251046e4844193d2cf0cee1e9435486591d66192429387951d5108de11b870f1d5d0a0637f82371d5d016e024868080ab1ea43d3855b0d361daa029c05300b6397c6fc80551d6a00cc6a582391d560a0402487ab0b920e642df85b703ce19d489d8ea524224b3c34a8eb10b7e079c2db87ab0b920e6433a913b1d4a01040198d4b04723aac14087a90f4a0d1c759832703fa19ca1a3c67f0cb21e3c03a86a91d523a9c37f8d2b1d5d0c9e34183850f4a0e4c22d816d1d52149c7284281888e238c75240558066016c6a58df900a608e475580550ef23acc22d81611ba10156029823900b63aac0198d4b05023abc02a83238876113c9728ea90a4e4aba02ac6571cbe37e4928912111b21d5433f80550d520b3437f8eb080b71e0402d42378f561e9411b42ff9d7e3bcc166c697259d08de1408e7280b70e4c1c6834700661ea43d3805b046e38546b44237a59e1a6c11b405ba59e00cc02d8d4302d637c202dc03300b61a546b4823782d6384202dc0330986014c11c8393071a0d1c3d386a100b60c8c703876f0c7e1ea42df87a50b8a157c3c88e0f0317149c3a4405b8cee08e401985bf0b8a08444278897031614d42af805b1bfa05ac6a8405b885610ec02d84471c0e058c972816f8a52376a02dc43b006634ec0b18d370a524b92029c393071a0d1c01983970b7e1e943d385c504a2014c96786770d1a1a4415a856700b63ad473e8ea11c223c6c191829b18361f4460e405b89860e341c9834700b605bc112c397071a0ad43d38e851cc63b2c192829b019505be1cb838d056a1e9c0b78df11cea0c9c29d80cb193a1ba464d416f8f4e47b4192884f112e10b470680cb053637da065cc170eae307202dc397071a0ad41c983471d02397c6fc8ea51d620cac29d82cc80ab397c6fc8ea511923ad2029c7a90f4e35da019c7a9071a1e9c1c98225046e08ec029805500b60d1c0658e1500660e4c1c683470b7e1e9c2e2855f0edd00ce21d8033070a0e4c925867525ca49542948319040a05bc17f8ea482df14a492a843b072e0e1421f83fb25423a9c35f816e87f71e446f281631c1d0fbe72f8eb108ba497217fc7911d9d0b3614d8c16841b2be4104c20903aa073c59d4209972e076c58040cb847601543cb877f1d69016e029843b04760894019838d0726016c0658167069208242a991af11e64aec0ab842723cd082611d80530876032c0b38055041a032c029843b0476059c95a805481970154029823b046e08942df85c5019619d496782090aba1a5417f82cd1d7e112475c42cd88860b3474642ff846e08941c680330476014c02a8209087619d420e805b070a16dc95483fb035e0bfc03f87a50f4e109c2798af90fc10bfe71284431c5d082621d803301964b948d785550a520bfa065c43b00660e341c982090692032c1f782ff235d109e2df838d01de447217fc43b00660e5c1c283930cea107492a8319040a02c414686bf05f60bfc21f8ee70f0a4a8217fc38507260c641c683491d4a3a147318ed31baa3b3c75c832505fe1c7c62143ef87260e341a4843b072e0e1433a84271d4a3a147318ed31d7e0c942248eb905f64aa41fd8e251d8e0a346be83ef04de2f42213c443041b4aac754420984124b3c1068e8508863a32106c63f0d2a0834166c397071a0ad421d8385088610fc7358ea91dae3bcc14d82fb25523bbc1fd8e2f051a360c1f7826f178508368d38ea484134b243d382091d4a3a1473184270d2a3b2c384829b0ede0c84106884d10ce0b341f78e24884f1ea43d3876a841310ec3d487a7087e1dac01991af070a0e4c31f86950b2a164c1048461084e399c770870924aa14a41a6831904c60812230c033235e1096279916a84133a24279841c83171e9c3b7416fa5520a3202ac23b046e089411f87a71d5639bc74880551d86015c345816f06420c9478292cf0d2a3bfc92e884f112e4c443b7416f9d223aac1c2838d0f4a1e9c0b783fb1c620fbc64287d1190d05be7378ec30d16015c1c6839306924b3c34a8eff1d223aac71883ef05361c2c7f64055846e08fc74882251cde08ec0b780551cde3aac703832307260e341a383970412131415a818a841339bc7558e0706460e4c1c68347072e10920b7c23f044a39bc11d8eab00a610ec11b8397071a0e4c0b38f0506920c940b78209084b0acc0c5ce911d560e141c6818a841305bc11f82251cde08ec75580530876059c782832507260e341a482371d220e5c1c284c5056a062e1fd8e3107de304a0b7c237047e3a441128e6f00ab0a6c02a4053847e014c0c5816f1d85062e029823f0316089496f8e6e82df08fc11282370476014c60a8e9080ab4a9c77f4053831646cc890823b046e08941c683931cba08241a380550cfe46dc0b7842500a64c1492e8da91d623aa492984c51d4910963d485bf0f4e17146fc8d9d084a38444718dfd0abe015c3ba925d0d2a3832212ce03064a49c4230416fa36e19fc0b78df91b3a10947088325250e11861068dfd053613147064425a49647a46fe416f8cfe4c149288eb5249647a47524055844a08240c591b31be205bc9648e6300aa10a20b7c209044a37c411d8e5f084a05bc73544258b7e) (ReplayFast.packedGroup 6 0xed431040c78cbe4a6202dc65b112101562f4929a80a716fc2db862e8087012402140518536041201cc05124fd00ce0638b0e801300cc0048223044e079c33a92cf00721a7475292bd1d8500e63d587a923b500ce01c80330012089c6ad82230f2e352a01cc009044608841138385072600e4029843b088a11049728eeb1db6149c29483190195014e0048221044e00e474882231d56012c21187ab0f5219d496791dd0d3a3bfc7828055112a2264454881300a600940138d871bb6016c3c38eea80b73c4c2948edb269a12246d94055a59e19dc94a40538012089c11180c91d5500e600492cf0d3a00e43c8879b0f0a3bdc0c58f1c80730024967869d04460c9c75a40098072014c004805b0f1239e201ec03d26150026019800900a601543c48d6480ab016c01c400980a6002402a84470092496a02ac00922422364029867f007208d43d487a5040a01540b792cf0cea1eac2e483990b7e16dc0f382010cb23b3c77a913b0f063c7202ac7a90f4a05bc08b8055042e114c7424117822e3b3c3c78ebe842f015421d8453044a3b1a02ac675072e0e142db85c525ca4aa4299828d00a90816004912111b2213c92680530cfe00e411a81e700b6010433a92cf040a08040658d2b06d60b3410b8237096e1a5476787791da508de3898397071a1e9c15a82ff053630f43ee8c26842f1eac2e483990b7e16dc7868ec722761de400042058092195c32c82171d9e3c34226931708aa4a2c6c9420184021134354871f0e0d08063d585c9073216fc2db8eb91dca44ec8e340098092014c01c8235001210ec226844f088e081402d82810402080c024830f1d1246dc92e8236861f45ac02485b703ce34ac78982cd236e497417f84b720aa36b217fc7ab0b920e642df85b71e2e3b2c89d87791e350b363d585c9073216fc2db8e851d3644ec8e442818502032c7444281a36e497411b80cb81961a0a11bcee11d7213146d840cb80820e5c1c280ca842f195c32c8f0d1dca045c76742059d1a497417f405b8f521e940b7400980a600e411a80090f123a6c33a87a90f4a0c3c3a885310a4e373c0bc8e8c80130124029867f0072497400482371dc21c7c102830f061a3c5c6f18659004e016c3544205809249748db8dbd0cea19fc10883210f5617241cc85bf0b6e1e9c0f382051e3644ec76582cd262e363c10b8f09118e23648d991e5028238340308280859b202c8d992a323c90816024925d0f521e943bc82048503012410b80831e1245cc463810711be378c926802700e508de0048053236e4b3c33f8049042200e43d487a50d2a08dc901931705020b341128779064a0d1c10b86731b250d1e3d487a50ce63c32192c6750f561e9418781fd1e1a364c25586e2859b014c01c8049242208da140c049262e0c846e28ee71b2e1c7c03980271bce0c3410b8001118e23648d991e50a6a0504708806122e908de96786950d2e1ea43d28ed30ef205bc76740098092497402991b7259e002446c88df249a4c5c11b8697050212ec6d6428180a601249088008846f19d46c7934525be3b2a004c04924ba4b3c33a804100a600e411e823500661eac3d487a5044a002434a8f091a56128477986e30f1e29dc102c6731e2d0026112804924ba46dc96786750f561e9411b8697040a00240004237a59e1a8408b8f08844b1c4c46342058ef24b3c3d487a50d4212ec6e0816f861e19ca02ac30d0d05014e02a8039047a00cc6ad8e6f009208d474887a90f4e014c76d816f040a3bfc2628ec308ee4a141908025004e44e46c38ddb1e0a020c19592d91c0d0816342829b24ba1c347f6884d115223a427087e30ddd05be01c823d046a3a440198d5b1cde015402985c90b7e479c16684ca80a701240298ec3096e12e477f8db70d0a497442783f3249a49ea029d2f7255a014c77f4055887600e411e80331ab64b9402a8ec3088a3bac294816e80ab00e411e8e6f0066356c11a80550d060c340b7cddb02e238c2065cf131a560a3202ac263259e012474886971dfe01546c3828503ea3bea02ad2cf0d2e3bfc13180491d220e5c1c2808f051a0d3408b870d1db5014e25d8db680734b3c0658281044a39bc024803304a2015402987a70cee18fc11b869b0d2a0c943b783210422213c92680391b0e0094064cec300e610ec222817725ca05bc77540399dfe3b0c01c827f040a0d1c6db80c9087611049548eda868f09fc01c83850b6e079c030808301d2473491043258aaa060c77542378502089402a87811e0908960658055071a0e4c11c92cf0d1e1aac3468349044a0e141c687a707fa08dc64887d9191908de3d2835926f108961c9838d0692079c33483470b7e171497283251da6089411b855c864b111419285270f021e3478e43258f023bda065c28100aa00cc0f38d5b047219a41a38d51259e350c34580571a8e0e5c1c687a707261a3c34683491ad20ad46b091ed064a0a6c42780cb112e4c421a3c7ab0f523b72191c0e92411062e33a87a90f4a062a078c04101e10a063cb8054846f149c3be8ece80ab014c0198d4b1cbe4b3c11b8ea500aa1a4434b8eb504a23aac7588281259e1a5c75886911d560c8c46c88dd224222a425f8da9068e3aa40bf8e1c868f4b3c3488eab0cea010422a841d09721224753844d09bd0c9e3d287791d2e3acc293864886474b3c3488eab0646)) (q (ReplayFast.packedGroup 6 0x1b760ee8e02856b100c12382b4866b07744b087eb12b90ad6001913507620ed41248403056a0d3c1f68013003e0da48f78335128a073c253896c866b1914328874b000644d41ce864f03ce23f419a86dd1c06273c08c86e31fdd1b76327864503ce1b7486448fd927e26bc6e7899b0bc60ba439a9122866b193c3228013003a0cd418088fd04d6380c4e786e31b8b03047cd49cf839e077415e8d9d0e6a262247ec7891ff50cd632286510e96193c19a86dd21c10cd632286510e9607a40f5826b066a039c15988fd138f405c7f98fc10e3a4c9a47ec11912860b0c4ae43358c9e191436e8fba856b1914009801f0ca2079c00e80b91212245c48891ef0e96060408c8f9d1fe209ac800424984920ed42018e1100de0ed41d8839d07da1914009801f0ca2079c1a7824706d247bc3a588fd122e276c4cb89c300fa271c2c2818913960ad46e28335105e209c0c381410fce1e244e789d30b0e424215ad073056a416247ec6450ca21d2c47e8e0f02323f9a707c1e903ce060408c8fdb1fb23f5c7f1826b0e3a3e6499380e71f7d23f66e78fe70f123f8a124c3b50762004c00f8249132e24fc8f78e0e84930ed41d8839d03d2004c00f81e704920da48f78e111b8a23f2708c9610fca257247ece1511fa384270ace0f13b53716327864503ce3712708c5e30c9619443d88e0f0fa21ccc3f389df1396274c6a38fcf0ee1383e327864502321b747f24dc58dba3712706c64f0c8a1b72701c73512c137fe4eb873514910af64e98735148106064998735122d05d62f382bc82b7056c0ba817f03023cc20adc15b1ee605cc79b415b82b605c48014dfd92c21b1449f4df98eba36ca6f8c73106093276301813f1939379e27b850c9bc70a6c3e14ddb83221e941e191349bab276c36289d69ba3265c39a89ae9b9f265c08c893e9b971f944d74dc59b82415c135906e9b8309d413790529b7b276c39b8a2a9b6f1ccc4e54db385d23f126d8c8ed23011bb63b18d3a85e30f8412c82b903220efc1cd82f105e61bb405180b3004101a60308069251d2a169488a8515121b0c54540bb802a003405d4dad9ca6368a13dc3dd0c1a365493586eb03261e941db86db228e0ffc13d83369b5305141aa875b079e44926d2c56f1bfd36863cf85db1105367630688c88d7b097c35e4d9989d249a26c9c0d9258104266c98c9f0212365e3fa8c829b274f045584d8f87b60b5c88a410982120e64558481b89aa48ca084c109193e363c1da8ab112ee4dac9b3845d103504266c793f7275a1e941da819127be450c0848ab1221209f41cd83df1af9364647187ca9b1f363c55842bd8c120af26c7cca50fce4f0464f4d878fce32926b2c3b50bd6131c6b281ac9b07185c310d11d1b2a18826bec7db194d35de39b850e9ad31d8c3af86529acb49ac58086ea8a3b17cc90687a50326185c40c84ff08fa133c91586970a3a1ef242ec3dd10b92f0e8968bc309b91bb612c86ec8d3b096434e82d50ddb0acc89986ed050d139623e84e49ac3434c6a8c4bb0185352e2c0836324f1351e30583df0f95350e90c85329a7718443e34d37a2b23062695c5e90c5932760ea83cb190f39540df4c63877a1ee260ec60b0bd21f2c47187cc982f17ac9c143b98bba0ee260ac4f50c610ee608f83b8979304fc6d04bc3915e20ea587c6f70de6194a580c083006e00c2538d11d11e70df40d748e98bd218341e181ad098e50148ea9197010600c2471c695232a45420a1c1430d661cec37146978d661a5c32948c98bce13cc31748378bfe20dc31248978c2a120c37984ce81d703ac9044895807629bc21086710f791e1e33f80490f0e0d6c10847878cb600a4425916906c207ea191c28306451e1602493230ea11e0e21f92b700711dfe01a805f08b210e42b280ed08391df629492f28ef314a48bb4777806a106a3bac7750eee2f243618bca8eef1b243628c608eeb318c5e686c718e91d4602492648e93442c446470d8cfa0412385c22f05651c1e9eb935118b51bfe085912f06fa06b20cfc11b033d0aae15584ac8d5b0ebc04a93b6815709ac35640a1814202aa377c0a7248d1bb633791be8d57004491e46a1915e228234ec25905aa0ae211bc613046d1a6e30587c68d0b22cc2c8468187ca1f32334c0c50cd119de30c91908ce70d948bc42a3a0c6427c1518fc68cd33b346c84649815a0a1a31dc3651039171608981a08b3b0eac6e145958c1e159a2afc3d709b90cde19b839a8a771834270c3e3232d130e1c28400897f1ccc7dd44a589f2046c2ce888488ef29c48f943478afa0d1a11bc0d7046d118627393e088bb4fdc29593de885b0eac31d442786d60ff2168c2d305a1108e2eb84228313370c08d818888470774312914f10a10fee1e9922287e704640c243ef8bba1cdc89643b99d8a4ddc287439985c60e4e1b58402869b17d405781b086930f0c0d8431987620c620d5c5f503550ade17483550eb60ada18cc2eb06ca0c621a3c1dd023648c2193c4eb0c610c968c9830f897618c217fc3dd26290b461ed91c4859b17ac31642b584d63662146c6110b9902f6252828301790a06399909a846f0f9c88e42278c121732112c2eb07724e4210bc2db263d081641788af0a19080631f86470dbd062e022844d00e505be89091b30dda084208bc04b00520b42082c65b0d51032e306862c8193) (q (ReplayFast.packedGroup 6 0x375a339c3d90ce500e621f8038929317cc906490987122422084c109165d00260048e4484ef0e9413b47299b2a2f0200dc195003507b60f68728928b296c6b349438776473202ec66300b924fe1ad8e5692770d6c5f5492b8f2644a248cc3d91761245e1e78d5c92230f046dd490d87ca36ba484c39717d1065e27480ed25d6065c0ca8437082e0082465c47d09d2232a480c6111ad21f2a47fc61111ef0edc1ef88d59b22464235ed0ab0df61af447648158f2635b23d7c1eb03da1e9c1ef839a8c931e9482e4287877e192209cc64f0c8a07ac0f38287027246a237ec6fd02561f9450146fd825627fa04dc02b013646c236ec8150dfa1ebc4ff86dd102a1ebc4ff83b7110e1b8a3d7c7f10dfb1ebc40a86e30dfa27ec1db87d9148a0f7c443c2e308011ebe371864f0c96191432887ae902b1b8c327864b0c8a19443f987f50f5f4dc451e46fda6e21b8e49786e30fe62472371c92f0dc61fc449546e3925e17a436d80550fb224dc94080790ee51b761ef86dc897b170c25e855c8dbb1fc43ed8a4c8cd3162c90e45a7874617840d044c38c1a465a25fc58b0c610e4e6e08fa104da3e8a1a4c5ff23350cd616083f4865f05146d2432b826e14fa15ec2c10c690ad62bd8c9c8493160493c412b8fe61fa452440b98bee0d22009c393002502463e8824900aa27b2009c01307b202441ef80b913dd024604880b98fa202e2048c12b031e02e43cf809100260f6c1ef83c513be26cc4e083a905d2095c1aa888706f624dc47f886f102a0c1450f811912ee25920f2c64b0c8a19443b6874b21ca07a48668019003e0cac0a9903a825702e43d6809100260f6c1ec83df07ba0f144b4896d131a25c44b5812b12e2263432586450ca21db43a5875921c904ae1748257075a24341a9812b0eb20792095c3ad10d623dc1828815023225ec4bb893a8173024400983db07b20f7c1ee83c50032007c05c8969131225b44c6897112d6095c17483a502a60d4c095875903ca21ac182811302324f7c49d41e58f42240443a887f065e169c6f1412b87ba0f644b8835307be26343d082e9078a192c328876d0eb23a7483a903d10fe057c78740b980260f7c05c8a5100260f7c1ed89c11366095c4ef83a5012204ac1618a4c82570f7c1ec89ef06a604f400f801907ba054c174818f078a37d443f886b203a0c140e7811327be259205cc09100260f6c09580b900260f641e289190f42063c48b89110eb231ca05cc09100260f6c05c812b932626fc1ec83db136e26d417483c5027a0d4c095887726c504ae1ec83db136e0d4c17483a510da0c14089811927be250a05cc7a1031e004c1ec83c5017204ac0f282b5003e0f6400c83dd02a619441ef864b0eda1d6409e902a83cb07944f642b5a6e209220f2c9af2382276a095c013078a181405c883903820f6c1ef864f0c9607a437e8668817304ac3d0818f00260f641e280b9056a4dc40f242b5a6e2276a05cc0b903ae274a05cc7a1031e004c1ec83c504920ba488580b884931f6c4f341e5935e47044f6412b82561f644eb412b80260f641e2864f0c8a04ac0f289ed0db6073c4a489770dbd079643b911e825721dc88f81d713cd02e63ed89a681230244009873100aa0f7c1be80b90f7217bc3ed89df0e6e28ba05cc73113a61cdc7718a248123004c1ed83d907be0f741e28dd1056a0244861812b14a2276c4c489ed137e1e84174818f221621dc3ed8da9057a02e451b412b87be1cd43e889de81730e341c584fd0c0e0792048c65107be0f64325876d1bfe02e4362809081731f64528409180021cd44ef8759138500762c6921c8027130c00981eb003207b400e80b9076e376c1cd800301221afc8c480c0817319143288249097e100c46a890907620ed43a5812b07da004c0f3801d066a1b7405c80e7048e07a43718dd5023237f44ae46e3938e400219ac12b056a1ebc0f389db12c21b8c08c85e5066a073c49989890dd61834077862e92132354201824903d607b41cd836b03ce24fc0c8812b0032064c00f836902a6242249fce1304da3862484c90904da37240af8dec921337340af8df291fb3ecc0cd90008257004c00f812a91ab372c4d546e383ce276c4b08a410232077419a46dd8dba09d413790b48dbb3ec41368fb2897f09242008403076a0ec43228013003e19441b491ef0e960fb40f384bf0dba373c371907304da4162371c1e70dc605c47ae46e384da05c47b646dd9fe2400479e865f0e2e09b401488d4897f006400f81e71ba21ebc4ed89610e6e046451583350dba073c52089891f9e056493543359fb609b47eb42b59b7a1cd46db4249800644d415a824908060ed41d8864f0c8a004c00f865102560cd43a584bf128a2424701836911fa3674371901902e23e4a47ec9490032007c0a9893b027a3d140b88fd4897f0ec419a801f076a004c095824908060d3c1ce8369127e12fc47e8e0d02321914328874b0026007480c8ffd0302273c1358dc4897f1914328874b003e004c095864f0032007448b89db132e073c4b6926b1b3a056437180c11392446c04a84bf139524fe00f80130256193c32281e7003a073c49f896d122e265c6ce86e30182272404a8fae927f1914328874b03ce04647f88fef0302273c86143358492100c1a783b507620e741b4833513a60af44ac8a4113ce04642f182e92245) (ReplayFast.packedGroup 6 0x8ec4b5402780b2001c020905b047607d484c40078082416c0038fc700b242647f48e3b1c7e3d5c013804f00fe4224028843b089e4b9484b85210a2e218a028cf5720c6012484c80731016448402880ba80ff3d5c027906300b242647f48027088e4a12027c04120b6016484c82230f2e4202020c0071f8e016484c8fe9005a00ac32d906300823d5c04080010cda013c46d9169269e231404b91a31f52098c8509081007612ac53780eb0286423c071909e809f3d5c84c804f2112016c022908f0e1201fa027cf572132013c262809a81033d5c0159063213200b40f782bf0e26031c8b488db008a4224027810502c219e4815909f28564cc2027c44d0972423a022c4470e1901060159063213201048b488db008a000438980812112013c11790808103426471d8e3f08b2062a032c7892141011601590630cb638ec71f866d05f6423c44890890d3e1dfa020d34f118a031c7d48263000212ac924400780b24264020905b0cb601940228f5708b211a4844908f0072001c448404580ca10ec020905b0056418c02c90991fd200b4022934326020204406924d1f5200048b488df0cda12ac53788c5012e098c85081430137427c33c870902090196020905b0056418c02c90991fd200b403280010e26031c8b488db013602047ab409b80b2426471d8e3f045e420402790891a8214b4017404f8cfa0414221804e8103016484c804120b63fa401680c7108e4934389802b20c64d0c0b0934b089e40ac8448705212d0196020905b0056418c02c90991fd200b4032829d213e1a64149865b057e19b49458fa9010209ac04d8489083a003401a91631eae094c0b0833b205501960328f57008a039c000928b1f5202ac980871f0e12111c847909f096e4222073c713018e09b41f840658056418c71d8e3f006a039c7d480652112062e6a0852d214208bc4b540e78cb60204055826b01361c4c244929f000101960159063251600040638841236600e484792a9045e19c403240419fd2010401380e680830104073cf5700b2426411d80e6808319d4020805921323fa471d8e3f02ee05e484090970446418c8db884f249a062c344908f0876111c34e84b5211107d64b0909683934224077c44123e1016602c905b01de425c23592e50a4e428411e878d210103be02c905b047e3d5c0bc8fe880eb08c484040599fd201d483182331eae08c402c908080eb00ac83a82451eae05dc121908080b3060c0bb909710d23fa2021c02b20ea03bc7d4808301d2153c000871100863d5c02c8449212e090492a8065805e420202cc059005641d4074803b0cfe196c35488d925be4c94844404381de3ea4015907501d2020c2a780010e2200ec33f865b018a38e471d8e3f1c7a0124014844d0f0e231c021908111b623641499169224223140fd821104c609cc13482e9079a48241bd87f9110212742548879111a01d46d983f5211204dc0b6814100ca072484b83f708aa069c65640ef818a00ac71c8e3d01de3d5c024844d133a1e12077c02b20ea0904073d0810f36013e84b9255005f1e44850402b9c7638fc0159089005e3d5c04c9099009e423c38f80ef1f8e131484f829b03ea039c0558fa883eb00bc7ab802b211200d443240ef805e3d5c71f802b211238ec04c9099009e423c38f8459053246dc055884d1f52219c94582cb04da0002027c02f1eae38fc01590891c76026484c865b096e0bec84f800105361c2413686af009e3f1c8db884b109a239443386cb0fd20b2205dc4c5213d013e01584b9211100be024802b211200bc84c804f24ba46dc84f84c51f8d013e014884b224245a44b6934f018e10ec7d4928b000100be015927d211100ae02b802f009e00ac7ab8441088a423c84b93331f5209ac391909f24ba07d4425800122d201e486890a08057013c017868b00ae00ac077908f087a425c92a886921423fa404b884122420844123835b210100ae017804f087600d4015908f087a425c8d7824710d240ac84081631fd100ae017869309121a2c02b82bf03de0bec99980011f520e4c0fc802b0d9e21047e3912124ba01fe25d909e809f00bc15f81ef213a3d5c0fb908f01de11d417d933300020a2c1c98a82805f426413890990d1610ec223843f1eae423c077802f006a01fc9a7805910823f1c890804e805f42647d482710876111c2218f57212e03bc01784a300fe02ec74992db0be20efc29481ac92db00a4a0d42718cb61a2c96f927683ef07dc6e9909883ef09c47d492df108211bc9458001048e197c063826d210200b40fb8fe905fa4c348504271a5ee427c237932d0d1a434442490a081e71c7c13840ef8d1603cc0778fa91f8e09ac015804f0d9e212c24491690d26231484c486580be4c92071c7090cf207a4226886525664224023902b16023fa40bc80e30aa6425a4b5c791210125a63ca909692cb09044b0c79b210113fe27f88188a574f7c9fb852b0ee519961e191d28cc7199433187b491e7071c0e285b111e51a7620e841f093e125c2dec5170b990f862e681a70c4e163a1cac52914dd0ace008800d02b1096616f9386813f0f8412c82b3043a1e941e08395013e0654764439587821e941f08259072a45f434e44bd8b7a12f2197c3cf065d067e2ee819e8d5b178435643ef823e0fba4aec049262d00762f2801c91d3376c474495983b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5be009819682b3004c5804153802614720a6c0131b61050e00986968273004c5874135802635a2096c01311c504ae0098c1c824f004c178411780261882082c0131ac903d600986ee8143004c0504031802600c2064c013019103ce0098bee81e3004c4a140ef80261caa075c01317e1039e00991b481c7004c73640e180261f3a06fc0130df102ee0098daa816f004c56540ab80263632054c0131c09026e009890c8123004c06f4081802623b203fc013029901d600993fe80e7004c0934067802602a2032c0130521016e009925680a3004c8cc404f80261eea01cc013026900be00986528043004c010401f8b62465a00cc60d27d1004e02786dd0dfa00bc3228651002600e436e806506d20dac3a590ef26da014400c801f02a61944322802f03d6079c00982870c9e192c7ad874b007207a448a818103ca019c49b813d00b5019e7e182992069016e3e8898880a302444f7404f8dba014401781eb03ce016c48e8013009e0ecc14484ab1d6d0196017840280b71bf40178013076604e202cc5e526c9014636e812a809f00bc0f581e72562004a021c3bb054101060ea919a805f1b7401782e30df900f604a8d2d104100e60c883b50f5d00be49786e30fca24ca015c21501c1009e2c59234800f009c7ab8007213200ac11990628057001c84c80271eae091411f90750056416a003c03d20b6009c7ab804108d2423c2369097087600bc844867d000e013c46c91b324a600e48158fc70086418c0f4822b160241d40798fa8809f00f482d80271eae0104234908f08da425c017908900b6259483a403d800e00f4850853101f2116c1899113025d00f602080271eae11b4028402f804e3d5c71d8e3f013211640209098804f001c0139099005e416c11e908110d2060c84b402f800e009c84c8869212e199c01f8e3b1c7e00f4017908908ae107c039869101da4782017c04f005e418a027c007004e42644349097088a00fc5f2908f26660d147d480010cbe09d408b403d8052001c01390990cce00fc93a841d2112119c847802f11a6418a017c007004e42644349097030601d2013c0070082009c07c90a1005e1194028402f804e019402086a300de001c8478479007a14a49a6905a804f009c831802f211e00f482d804f0446019c0409080807b009c8318065211201fc1059074805f01040038465212e05b404d902a804f010421d80070cfe00bc02c880d101645a48d98027081a02ac23284530946128484b90891f52000492981f9205600f482d40ab8082009c2448059101e22a4017843b211e02ac82d823520ea1c7c26f40aba11e016492688df0cfe010421d871b0209009e020800701f242843c790970a521154232934d2112423c013905a80b3010421d80590ea2416a04dc107007e1034251849f11e2467a02cc02f008210ec0038675061a25747d48059081a02da02cc00701f24d3402c90a0805f0104003908101361e1c83a905b017602ac7d4827f08b600ba05dc0071016448481787912056428408380f908b6444c07840ab809210ec98b409b81360afc351806f04a1026e840809b009e019c040409b857e1a8c0378252809f0194844867d03d2010421d82232102013c99c8fa8809f013c040c16b2055013e003803f020e008404090970a52013c9a6408180de010435180070ad211e425180f9005d01fe0329089008210ec11091eb20b50196020845512d10106003930d21421e44003930d2142010482d92e500b314a40284041a102001c98690a10cb200fc02c804120c608a411790751eae00a403285290ffe4e342448001018e1c4c136884522d221cc46d86cd0c721aa2032c22f1eae001c71d8e3f212e0194039c16d205501960f4803f020e4eec033833b02b200843098065090a147a032c03f0ffe013e372919e80834204003930d21420144015907504823d5c024867f00b2001c01f8e3b1c7e14a43ff938d0002013c02084a3092e127c08581071f520f8481581f9211205bc4204059800e38ec71f805920c600ac83a82411eae113c223844d212e4224847852900821ffc0858497093e0f8202cc0071c7638fc1178f57089e111c22690972112423c2948d4100d6151c25c84b703fe1ffa028c78f212d013e7ab80490cfe00a4003930d2142196484787112565010601f85290ef21ffc096830b0946127c0d740278cfe00a40774007800e420402c9099005e001c84080271fd249540bb8f56800f001c83a80592132013c00390750082019401d8fa900a2416c039807f1eae012498b80592132196c406924d22d2237c04086a90e36423a032c05120b601cc03f8f571fd200b401380651f5202ac85086710a4e107c22a8465013502ae0248fe9012e4294423406580a2416c02c909900fe3d5c0328fe9005a009c33885270842107c251845501370724847407f800e090483a407380a2416c003907500e609047ab40738876016484c82070092111c2269089211e01fc01d84b71f520204420912100e6083a040c0271fd2025c0fc90a100f2000203fc027000e41d471d8e3f1002000403f826304ea3ea495484a301ea18fc96d8e93093214840d3843880ff016484c8fe9005a081c46288412242083c25b807389720a8a028c007046a41d2027c67f008308a48314027a12e01643ca9098800f001c020905b00b2426401392552142) (ReplayFast.packedGroup 6 0x28544bb892684d715142f592d3022614542b4840b0a1a08a42ed873100aa09ac50e463984a2258a233c5d90a8a14542b4840b08121b6c02a86bf0e62119a20fc41f141d094620582508c43135431745c7940a1f94500454f8c0e0d122a2c1b70a8a25d428a858713ea15a42a38a050b8e073c2a745c7836e102c2ed87330a1622d441a861f0a9f247c9e0894c8a8f06dc9b8891e8a8b06dc28a85450aaa147c22f8a068a3f06dc28f4545836e364c48f452da4de155422f451f8fb22802288c40b0812177c288451d906a208223fc47f005d145e04784908a2b145c28a9367036e0c343f289348a2f1f6428ad3671261144636188c089bf06340c7890b129a129c49e43f18816101c1f841b782ea06dc3f98a1a896f434c2629060896b4f6c9f04475828a23848c6853e836f1fcc25a81b70ee611d225ac7dd0fe6293a255c687131d06de3ee87f3036e293a254c7550b9508161079242836f08149f084d5036d08163f98474836f12a43f9895f0bc2081451a85690816101c20484ab13d6019c2e589ad0eaa0254248889d114a22dc41a85430a7a472c09b81b724de261a255c7f3003212a44af85e1040a28d43ad83c703b60504108859311662762254c2050ad21fcc51a8457130e0fac4748474840b161c2b487f3003211d410284a18786171c9fb4205840a257a1d6c60511090c863df83210759126620c8fcb0ce21ed223ac7e9149511a68ab850c840b08145144467891e1a8428544578c0608cc8c691f2883f136449143938d4e11421c5c3a306ba44c43d1431387160e0c095404187d204aa00cc0190fe60c4a00cc04107262e0400c40418082261a1c9c041083e0e4c4c7441f8626107c1c9845688b74eac0d644578fd2294a20fc5e9003213d4343401989d600621f0c5eb077e20cc0ac81ac803318c418985690b1a0f8400c43b98e6e0ee2102c40b04090f862058927040b177408d820512b10066020890f0032242a1d6c76f0eba001a1c9c7dd0627102c203841f07260eb4935860d062604dc22b893508b624e46a3875509d61d4c31889270ad2162c1f0892888b7107c1d6831308ae1f4449a4457875a129c20f44538bc6177451643f1841e22e429f43e187e20c9c2a143ad8726010448784f5075a262c1d783e1131e182c46487530c6225f44bf85690e660fc445788fb0497092c4c343e180820eb43e8898a875b010420f890f09ea0e4c20584070bd2013c02a80270c5e263c3188731130217e43ab85690b1a14f44bf88b9115a38ca1c9c41f00820e4c1d6890f26e2262a1d6c1050626258a1c9c41f08160e4c082860d1216232427a86310cc2254c1f085691282177c3648733075a470c3d84393883e0104487893d20360e4a20fc91f09ea01044ba860d083e0d14502441f883e1f44503441f923e01045c0897487ef4ddc6e143f18bc6102c399850a87271f441c943e1820a18343a989548727263c0828966868b17a43174327916e22aa189c5e90c1a18b42c5827a861b247c027893885ab0f0c095409f85aa027a185c40b080e1d5c2a242fb8c0a0f5c3d0818f081610242f08885059620ac09f87a313a109fe301818f081610242b88da104fd0bc620584070eba1512165c18f081610242d7883f037d0b2630191f30af620ec8a68232854728a409489d885231d9c91c4287831e102c20486030af6220c13fc8b9046509c62f5862a8477179c8ae404180820c9a11ac5db046901062c6858b0ad2102c02088ad0476180c11988bf107e47cc138827f050e0a44027829b129a177414ec11b0a190a6e0278603046622fc41f91f3081606649fb87310a1617641454291940e015439882291c66044c87d8966850f180c11988bf107e47cc09f88ad031e102c20487a11d1e220c0e785d905161f64143428b93e6247c9f1894c850f01543988229022643ec4af427f84e2162c2c68041115a08ec2b48603046622fc41f91f313ea013c51882738fb228a2138c58b0b1a0104456823b0ad2180c11988bf107e47cc13485cf04e228b42ef8a1509e24a043e88a3084e3063c20584091b4217642ee8a05143a258c135c977126909a63018233117e20fc8f988ad031e102c107879f06ee28b450284dd0a1a073c08990fb12c508ee2b4840b144608ec51c82518e66176c285423b84a227e43f98a34808316342c58569107222e411d85990466288c2ed85dd1472255c1e1825113f201044f2823f0fba28ea128c04f147609163ec8a34847716342c5823b0c0a180c51d84eb27c228e43f28a34847722e441c8569031e102c2048233144608d451c823b115622d444288350f4228ec02789f912b201044ab89e5078608fe1f2812a847715a4205850d0226046c9ef8956846b102c204879f0e66443c46142338816101c09f853e845f1cc402a422b8762478a114c5110b361452111c7e10fea1f8410ac7e70fb63362108c7a31ae236ca107c4090816220a105c4e7222107fe2cd85990eae14f20fcc6d1005d07de8eb8d9a81c71834071919683eb185c23e85f5012207d41c68385232e00c40d641f583221bfc2e641ef876a21720e4c3df076e17cc0e441eba6d64f8c10093ac83d31824273925e83cf079c08c811d1685079e58f811b18ad07963598e988027004c6c1409f8026027a0e4c01311a9065e00988f68317004c47f4183802624020c0c0130d79)) (q (ReplayFast.packedGroup 6 0x107c0c78373113a228445b88af065617ac08292d312f2044c2b6850c86570a1c13980190816101c4a8893d0ada0cac9354373836e0a1c204848f09221b0c1b9441f83fe091430087a1036e0a1c204829b0a2222742488373811e3c544af430d850e102450e89631e2a0414047898b0922063c14d889c846b0a1c139850900323f2c36d41ff848a0a1c13984070b9e17642ed823502ea254c50e92d300aa044c3988229115622dc0ff423584e6176c2ec80190ad215b43188a1112a24f6c50441b7836e173c40d41b789aa092c00c86310ad206dc505830d14260dcc317860d046a25e21b9c0190bd21f44508430d849600640db8a0b09aa18c42b48287009e351c9408a110eaa17ac2f3879f12a228240c682050c0625e4253841e836f13540db9232846b063c1b941b7849617a411a854509aa18c42b48235036e17ac26f8372846b179c18681b70bd6137c2f484d50c6215a41438235144228746a3879f0eaa081449286030c8908d62f3830d036e17ac26f85e909aa18c42b484d9050e09cc2298a531272129c11a898e88a70a1c6a383df0eaa292c49884d10f3e261c3018204861b092c50b84d9146908d63018234850f06dc12589f9050e25340c682730bba046c00c89f10ada102c28688ab0536281c2a38a0504fe145214dc40b08121e843008884850f09cc12581b713f200644f8856d0816066414d8287117222b428685d90bb60a2c5024287849606dc4fc8287140e1804139801913e215b42058407046614fc4ba8137028218341864287853609cc12581b713f200644f8856d0816101c143897507d649bc4748137140a176c28688ab116e150c3aa845e853717ac13981b70226047446b89c4850f09cc12581b713f200644f8856d0c0609fc1198a05117222b414d4273836e0a1c229894d04e6281c4fa852b0b8d114e0db828704e6281c229851592ea12ae5c0891e88a7092c0db828713f2180c1398a07003227c42bc8233117e20fc18583d322b226e2143c2730a2a114c2de89670bca18848d2828714a6149c02a42878bca18841258a3b0f3e178c14384aa8c4f05d4510462189de24e22dec5e50c1618bc316857723261e9c277918b096216f40e7890a8b7b101c71085bc8aef464c02785770a36262a2bbd1930a36147e3f28986840b102c203820488a709cc518804f145a1e7c28a895508a6464c00c824b1446164c143863112fe146e25d86ea8a2b09cc12580190a2a28c42c98c168a2b17ac9ad85eb0a524b4a165c6270bd64b4c0c887a7232612c428d4273859609cc3e885150fb2292a28ac45d26c10b2e31082cb0a3e145412580190816101c4aa895112ae24f42bb87570a7a22fc3e8887d12c60edc45989471b520be44a546218596147c12581050fa209ec4b145af8bd648ca28ec5df07e1145612586010c0a255c0828980861b13844f042cb859605d43ec8a1a8617073c26e42458496091217dc3d91d0d0b2e0c687a10496102c20485e10a3a0c2c28a85af05962604186860505c2220c41c81cf05f6466c98f89e48597092c0c685e10a3a16bc51185e50c1a0b2c31645af8af60dca28ac24b0032269428a899e8a3b092c0db801913e227e428ac57706e50c2e2f0818d0496145428e860d24d634ac09b830b0a8b1f4451c430b8f42102c204860111760c2a28ec5150bc206343d080190816102428e860106e616bc2bb88350fa6208228ec24b14464e1418645158bc206343d0824b081610242b482cb06e6260430285af039e14721b9c7a10816101c20486010eae4902186c24b12510b2e2b485e1031a092c935813704d6129c494426b8f4218041f8424b8a8a092c253830c849709ac125811b04961514186826b0c7217840c685150b0e102c204897f0232073c1b989cd14621e8430283d7110a0b2c415813d1042278c4d1846785c24c7a125c54504d618e42f0818d0a2a161c2058409049625fc0e7837314621e8430283d7110a0b2c415813d240e06844f189cd073a0eb61ec8e8286e714542c3826b039e15142038d47233a15542a889e3027a4082125c26b0c72178428a85690816143445588b5115e20d447d83ad06e6262c1d7873304950eb631c86070bd2188423343738a8a0c3413586390bc206342058409039e187c2ce8dc306e6221430283ad1362266452943ada6e20c3613586390bc2063428a85870ad206dc2058409124e192c08d890f0a1a073c45588b5106a187c6e1893506e60eb4186463984d614542c38569081618e449289270bba046c28688b5106a192c48781cf0c3e167449a822d1225192e28a8587124e09ac08d81990a8a101c93593fd0aa615540a4891b1a8e24e43ac91df201d18e62a28607119218e4322c4a712f918e613585150b0e181c4648a150bba15a4205811b0a1a22d441a81cf0c3e4dc450e426b8c0e18e4322826b1192254a135c26b09aa181c9f446458c7209ac26a86072342249231cc26b09aa181c9f4826b0032254426c895e84d714542c38569003209ac322895512a2119c31c88b111360e4c4af46458a8a14542c38569081610242f58f1525a6023c08993c1124e11462ec84910d4214321c9c407072509ae303826b1162226c32285eb08a24e5449244518a8a14542b48019080e25dc49184510d4e24c2322c6070c8909ae303826b0c8b254c464890a84d7151428a858704d6) (q (ReplayFast.packedGroup 6 0x14140a481210221081600c820512b50a1e30a819684d700642ea85df143108d600c8235144e176450c4251819e23ca11ac5d10ba62852067c0d3019e008207fc40b080e11d2042c7f50fe22802009c0ff027e004c49e814112960f8c6ab401381fe050409f8013010a1fd409b897513c20f8c981411784d62062042c137027e09e41ee90ef038a49bc8cb85b111ce03a404289350faa24e207fc01301fe045c11a825104f2021411a811704f20a1c3ed87e714a50a1e40a87e7145909e63f8898684a303fc0098235022e101c20585fb0a7e22e444f825104f24f7c14393f70a6227d2143c407081617ec29f88bf10524f7c08981850fee0d7415142798fea17ec2038975140a1e7c2ea87d507e2281c70f8e2908aa12da128c1e10c3a188c4ba8279140a1f541288a0684f310248a18517051509ce364849484d714040484235822e255411a87f5129908d649e87db12ce186411987e712c508ce2f78196840b1fc44af4117880e102c2fd853f117e20a441f818f08ae075c0df88e11d1e0ddc1f885cf0ba6175408b8967129a254c0f78962822f075c747811713ea28c450a8a2d03df18540e4411783ae06fc1e983c51d1e045c0c0c7f1149d045e0eb8117140a27844dc89f3078625240c04117a5a60ed408982790309004e07f801912b6289c0098a47022e26140c784570c0604fc11989fd117224b42f892d30226239c04783b507be00643c989d51af20a844d48a1903de290c40e93f722a210041a787310d7e0afc90241ef8f3e147208bc0190c320fac08b83c3148606dc11a401380321e4c009898508ae06d44fe401380321e4c4ea820513d207bc52183c307c6004a102c60107a21d740a082f106a60ba49c441ef8c2e006418681b7876a0f7408b40ff803206dc0f7827312b626144968019061e28641438a430bb60cac2d885b7040a275407f86c90fae26a433089fc840b14249a6840b0776438c49591fb040a22ac2868113063a06a41c3838f013a365458542058c0214d42058407116e0a6c29f820502ca09aa195c5db0032102c20487fd13521b2407f89d50776235c0d78113011e14343508494861f00641438a43125a25dc186c7d713f90a1e28483c304fe450c537918884ff0f0c2fb8895017200fc07c84210cda1992139c7db03dd09ae1358ebb08da3532135c45508b23552134c05f23b21592102c019080e38a41358e1e83df06dc00c840903de08144c2893d0bf607842e8890f12ea25dc4be826904e61244247808f2286262c361898684e700644c284db130d09a62058407113a228445b88af04d108160f78019040a291c0f08272840b0064102827f12b607844a6427f8032398412889fd14861fb451f425183c212aa102d26f026e101c205845f0eaa150c45c88ad0a6a09442e8850d0a16044c39882051702242a102d0d324de35b4102928c84a300644ad8e6104a2290a139c939094e281a134c53f02be1432102c08300c20c64159836b1a6107be0db81ef12ce00644ad85d10bf606dc49e840b080e117c3aa8e0b1172453445688d10a1a189408e8947040a258c1de8c3712a6136c4af42058032256c3f5895e83df00640f7820504d21f9c523426984d2147a135c4550b1d09a63f3824b80322e0449642358fd227f2102ca53040a262a117c13724dd081600c8a430ba2102c203845f0eaa382c45c88ad0a1a04744ee81ff0fea28120ffc3eb230507be20585f7078607fc2e88205131e116c3d288b111464eb435f822f1442293c3fb81ef140d08be2049145092908162e885fb0816101c9fb93ad1cc21cc4335850b115622dc29f8141013625ca0ffc019148e39844c241b78032102c204818f08ae180c09f823304fe22e445f914d115a20fc0db81bf06ee230c2e885d912b627f450c81b992ee24b20dbc01903ae256c52193df02264fdc3988228803308bc10281ff036e0a1c139801912ce17ac78a92d3011e044c313840b0812114200cc2730a12092c00c8593050e013c8c9860b045e08140db84070c62305c31689630bce1e7c25d918b12a6257c8698fcd1d76421428881b9127908be10281ff04e600642b4822f0ada284c60b8950845f08140ff824b1476305c4ab420584e6092c00c8205141615fc102824b050e07fc51d804f147209cc2ee81b7081610240ba8a17146a1b0c24788a1235a22bc4e8811f0a1908160ff82050c0608d4134813f04e617740c682870816101c29f83f111721e7c4568a53045e142a134c60304e6177414385090816101c0278d470eaa14f413488b8846b15bc139420583fe0a1c00c8205142625e48c986eb046a15a418742458282150a11ac1ff046a0a1c3758273080e49ac09b860d0bba006420591931a8e12dc3aa8543117222b428684bb036e09cc2848019080e18bc84185e703364b6c7db4205840a07fc14382730a12092c00c82350aee164c3184235850e083e2538938840b09cc2b681ff036e0a1c4c7804f13160944458889b0726261a0ffc28704e6102c3d082450c0207fc0c685dd053622ac10782350ada09ac102850d0a1604dc3ae8113023e1cc49358973063225ba11ac28704e600644bc926b026e15c4135420f848a18043d0827303fe17740c6820f10720f5c18541ff82ea07fc12281b7050e09cc11a830d0656254c082827f12f90cae0ff82450c020a1c13980190816) (ReplayFast.packedGroup 6 0x3e08591768017003c005429b801e18f214ac3cb07922dda148cc8919d50a2e9c6833281cb0394199427988fa379c2e640e581ca4e32139d2db0ffe46e2135c5e30f45092e3b78ead000d09163a69094846b044c8fc420f876a4412102c5830b2241aa0fac7e7039b1fc468f41b9827a20da0d3d0fb0bd606443d3860b2326351c9408c1709620b2c28385cc81c717ac26381ad006e0f8c071808323a9068e9ef81592285045e1ef914681ff2b9c08b80ff0fca1fcc574804f1579060e41c883b0ff221e414a4169878204aa08bcaeb0fb22b9a07fcae50fe22b9a045d12b2335021630884fd0bde1e943da91510e820df41c181830d721f32009c6710831003e0428013001e1fc404581d301fe261a045c11700261fc4042808b01ff129c498408b811609e4009408b810a0f7c0b4808b01fe0606379818281ff004c3f880ff146905b63aa93f881ff004c2ff857301fe1fc4045809b13d505a604293bd022f045c0c08012822f1f6c009408b822e0214338808a822f004c3f387f11495022e3369228810b0214009401989d24a92009c0190026291c3ec8a3e8027004c00c816d13fa003c0e7826a802700640458a27002628cc2b7801902da27f4007808b144e17740098a33081605a44ea892d0236143445588b5116e20d408b859d13d2119c4d4416d8032004c519824b059226120b4c00f08160ee208bc75b0816101c2bd8244811700641458a430c2a022a079c5031621004e00c80130c221f2c1ef820e8027184400c828b14861d9c3b189e901e6156408b89d50026289c2f7811f025a0e0ca058051026a19b43da411f8f4e1f3431b837d0072173435a9150822f00641458a43077a1d8c08b813500ea19b43db411780321844379816881e700643b389e90ec60a2c521800f081203cc51385dd02da1bcc09a801313aa0ef46d38075025a26a43db85f307561afc50c8a3f012a24b424a88a5106a216c0d193b1022e26f49a089fc8027003c2ee83a705d21cdc1aa811f2716004a0b6c0190c2205a68c8820e822f003c00c81d124de2612079c0190516290c308808b8466083a039c92109fa18641b9821a802b105420b8139022e02ac27289208027003c205811f0a25003e0fa8019002606e40fa80190026003c2bd8a32801f07d400c8169148e13f400985690b0a2834148801903ea003c4c2818f002616145068169148e18444ad81910be21e9c27e85cd0ad227a41e7813d06b600541da818b07be290c3cf8073022604a44ea82e90e6a0ea4182886b10ea21fc6d982550eaa0e6c57d855d08664582039c1f5003247e44ad401583ea00644ad89fd002a1fa49ef8a42802b00640fa800f130a27f40ea89e906b6004c2c28a0d02d2291c308895b032217c43d384fd0b9a15a4203812906da0054039843320ed00563088015090e457c92c84110269003e0fa8019002616145068169148e18444ad81910be21e9c27e85cd02da069c007808b01e505b60fa801902d2291c308926082d307d400c895b002605a44c2816d0af628cc195827283731604513416d803207d40dc416983ea0064139801903ea06e400c81f512b60ed40098585141a15ec5198581144e101c45989d5125a35e48a18123135203d4178843300ee27a40a881cd02d205b47a641cda04205fc7a040b58c2601fc0e640a5814a02d401041f58b06004a0d3c41300fd03ce30984fd0be206440e3911d14e201fc1c690c6815b03740fa401380261f6c0d34013834e08140098019146603cc00c830f14860a6c4fe80ad135208d4135c985094e24b211ac7a10032102c204818f0c0a24b44bb8a1904d61b24442889d092a023c473928d0be2044c11a40ad80320a6c4fe87a122260ddc4c2818f0c0a24b46bc80ad276a08d21bbc0190cc224b214dc01905360c3e00c830f13fa07544968985061b184c186430fa7be044c1e185f70f4200641958985031e181449687fd12ee26a411a81b713aa0bc417c89e885e30f5c0c787a100320ba43ac891710ee442c88489bc846b00642058409144e08d423440f3803228cc079836306b60d844fe89e913aa4f2449640f3803203cc139c7dd13f906de1878e8b2516148a079c01901e62614302818f0f42102c20481b705e224b44bb93df251a286411a8a43011e02b444289a9113a09ca178d1f9036f006407989850c0a044c0db8a27025227548b789e90a520da483d41b98fa2290a0dbc019081614240dc81b70a1906e6302818f0f4200642058409115622140dbc1b9046903ce00c861301e6044c3ee89fd06560f7452181b7232e289c09b82f11ad60612178c40b0bb61432079c01901e627f49ef829b8fae290a079c2ff251a020c01d80f2834f081400980190536069c5218a33148e00642fb818b041f27f43f98a3e834f0bc4102829b0fe2069c5278a4b0be20dda0d3c7f505e2081414d840b08120e4c5298a0714624fdc19585d10e62263c107850b031e17fc45581a711090e4e3f8829b14960bc410285f706ef062c0424373898a159a0d3c5f70f4a0644203914327be38b47118529034e127422a87fe8657184c17f83dd22864f7c0ac9196841f17dc0c581d7041e263a187c5f709fa1d1409485890a650c362fb80d9038e29c4a02809d00fd0bc6009829b147628e417887f513f10bc610282a38bee0a1a14dc7e7051700643f28a3e8223)))) (q (q (ReplayFast.packedGroup 6 0x424a26bc1bf08671fc42bb41bf813a06fc2e785d30baa10cc0c58686886706fc2e7809d09ae0edc8a887b90cd610cc2b985470d32168a2b9c4d7037e10cc2e7809d076e45443dc866b0ba6175c2b986970d331b7c0c885bc88671f6c21945a38ba6175c3ed8b528ae7174c2eb936b0d2d135e2b981bf837e135c2d146918fe23182328c7e716a1168e3f88ad689af027432881bf09ad14fe3f88bf68927046c29f819f0b461684418882f114622bc24944d78c22467420f818b046617dc348921b085a2ac456f82f103022a9433682ae8927124c26b850e8d23151c3f88a888ceb1f9c53546638fe23012328c5c7037f027433a81bf0ca2062c8ce85f70cb61a5c1e68691013a1fc433146978fe22d3a348c5ff0c2208cc2c187f1027a1a4467d465b8fe2324a328c1bf0c8b1f6c3f88d08868f04f41ad8c86837f02740df83bf0ce907062ff81c109b631dc653822b823245ba0e0c5ff106e108c09e8c46837f02743ed81bf094e15e20dfc6750f4a1f6c04e85ff07a607040df863d03224eb49fb81eb27be450c089827d068e08ac2c184e51dd204f40038781190d0d1e9d693f70cd61b7c35a85f70322150a0dfc1c107a60edc0df851f11660eb42ff834723361fc441c8d190cb630120dfc3d30bfe06fa0e0c1c126d618f63f88b6a83830b841e985ff076e0704459931f0b06139409e883709b61a4468c44e58fe2329a0e0c3d30bfe147c0dfc7a31056445c0e081bf018a04dc27285830845139626a84e50c79147e3f88c7689af1afc3284347833217fc5ec8645192e20ac1a3911709aa135c0e081bf0a3e3242348c35b0236321a344c7e70d0f1fc46834675813a19d433dc4a7082519e63f387f1180519d604e857f0c220f7c3e58755233a0e6410e4427843a0ec43f387f118060b84213421d8bfe1f9c3f8821d1949198e2538ba68cb720b42ce46538bee062a328c731245101761b5805c8c9f0b8c88a464b821220845ea4645966220845ec463d89ae136c67a463986c20fca31bcb7110422c0a2efc67b14b10efe17181168717076c1c5417ba48a177a0adc15b02f5048e1df8122830306049de4517874e145a00ac193002908ae1ec822a864314d4190462187a2188222cc51113410d061a0917084d31164134462786a24a0a310c1411bf10fee0e783fa8ba3073c91140e78786039a04ec7f5013914c61e483cb16f1027604e85108a3f031409b84e58a62189a0dcc3bd00ea1ee204ec507013a06e43df81dd03ae13947308b9109b62e62272c61b0ba23c020dcc4e5013a467430881b9173232ec5608c830bfe160c26b919b027a0d6c658883b085e209c0c281130a3e330c27e85ef010a1624299855d0f661d8c096811e8a3f046c0788b3c89cb02741f5861109aa117c0dc8cbb1582135c65880d9085e071427f853109961554331848509ca02d20dcc4db0be102763fa86370a3e02746108b750ba618848ce8c13079e06e231bc7f50c6e141a313c60f085e189c927812d0acd18de2f88637013a18e20dcc583037118e62c185d3233a0f4c41b813d0fe2320a31bc51f0815189e2768d328a3f1fd428f46218fb630aa1a3c5d3068d16b63f88c268a3f141c1f584d108210d1e04a8346855f0ef43a187b684a3080c18e40cf82363132053c0750f6d02763fa82ae811b184c088808d014e0274067807f038d04963cf873906a60ba408e85ac811b184c088812504a201fc067808c855f186c3108223055e18840eb8b810a3d18863ed82af0c3607740eb85d1061a03c45ce45d196822e04106448389da35fa078d143013a4dac2fb8191275a4fdc33586df09061bcc2de804d01e203549f74125877604940d442af9e023a8c2a387db158a030c8698e61055e12ec2e8461d9cc214422f8c7f11975023688e8389011a29c22a1c60f0a864b122efd215028517463708991150a43622a3c5470b8f1fc43ed8af48b7b1eac73b458f95ea136c56d457f8fe21f6c3f38d288af31fc45df45778fb630f20c0c3df030115ce2ea85d30fb6342a2b6c3b326bd151e2a38efd082115963f387f11875151e16e841085a71f4468442d18fce1fc468b421d811631d2093c2d305a2087409345458e6e2eb22a1c7a50bde482a146c7a7051914fe2eb83468a7b18446a7412382460dda298c42f251d02463079197029202420bdcfe11e563d2c0bd8f508a5f06548ad45278aa64a3a28fc7e7173514763f38c548a2f0ba408c90be88231fd420845118fea144210ac2150fee1f8c3f78d288a2b0f042f780850f721b4c02885138dee1bb2288c7f10fce3352283c7db0fe2335a27fc0c308be1d7c09c44e5806a11e226fd23f233d132609a8d3a896f140c1b944ab832a352224ec47d09924b1c09c42a98552299408c8aa089230d8c704448f86da41ec243c36306b60d8461f4475a44e31543998c4c88b716cc45344578e66143a229c0a3016601fa046c5b501191146281872e86ef028c1bb44338ba2174c67f44218fe22c0a20fc7e70fe22bca209c7e70fe22ef2208c7f11581102e3f88b98802f005c006813088131fc43ed8d20880f160c73243f1a7ee14bc9d643e786ba04646a2439387ce23a21bbc0b300410dce36b86d3005d0cce3f88cc8861f1fc43fa8cc885e30ba41aa883c8597207c65b40158f4e186440c850109fe0fac00a40a5814a4522164c5b114fd) (ReplayFast.packedGroup 6 0x11a42b986910f4620bc45787f10d3a33ea245c0890d2e14fc21085a3103a0d3c044809d0bae17540ab80ff0aea122c26d90250112027430d86850d2117562eb834f06ca15cc1c786910aea174e09f84da8b470274210853f04c6022430d86970bae15cc2ba838f027e168c0ab83f30d2222cc2c885751daa0e3a2d1c53f0b1f0edc35c45738fe2340229fc0890d11147e1a984db8dc61e8a1f9c3f30f4512962cd8808893707840ee8b348917050409f8b8888d31e9c1de88eb0cee0d9422f86bb0eca020403a82af0cde2f8a213c427164204745a644278232046c62f442181121912205c3cf0eb615aa185c30b10550fce08c83611ca50f161f18ca6866b446414ec3a107920cd2044c7f5011109761ae83f281131fc4044809f09262e045604127891611a2044c09d024e097404f829d01110c2e45b93a8853b151c131c6610111097604f84a70b8d094641584a5105d08d63ed851e837b1f6c31e4127813e129c20f409f813e049c0de82a3046a075c2054235813e049c0de82a30816027c09381bd05464eb49fb866b0bee064404e82350dbe1ad435987f10f4e33242ba813f0c2a32643e385cd078a1d5427b856a846b1fc404f8127037a0a8c560812726d606f20dfd159185106f604f81270a221754209809d03ea04fc2ba85ff076a0f7c30a91590f9615941ff875507a60d3c5e48c87046a0b42093c09f024e06f457c840b013a1fc42e98b3d199215d48ac8c2707a60fec26e8c53107222cc4568cc309f20a720dec1bd03ba075c21041bd813a06f40df87f1076e0f7c5d98637105622dc53d861504661f2c5d587550936050435c8b8c837f1fc40de8263027e15d42ff825104ba22cc31d81bf107220b43258821065e14fa12ec6af04b9098e04e81bd0fe217fc1db8b5f17fa208441591172336326c35c80fe84a30f7c30a915904661f2c343825116b1097612e882b105e445c41384dd0cea0f4c08c9159181d097609f857507be174c3d1861522b208cc3e58c0f18ce09463aa83d31bf506f64cc8546824f027c30d85a308b2049c04e81f50cf2104c0de84db22b215941e984dd107220b441081c18fce2da20dec13f0aea174c0de8836824f186c0938999006506fe8cd84dd07a634da093c263013a07d41ef8413024e136c20f82e1037e20e40e0931f1b0e1d6c21341c1905a1f9c35041bf89ba06f61e991590ac9049e209813f0aea174c41b83d326da159204fc09f024e124c2bc809d0afe10249fb87310bee1b742fe85d3037a136c2c78bbf25a604fc9a08113187a0f4c5e18c871a321e4c1b0851e837b027420486dd0bfa174c31288cd222e02742fe84d709ba466c1e984e504ba10ca093c09f024e124c04e857f08124eb49fb866b0dbe1acc32682010bee1b742e986e50c46027430d876b25a6001c8bf8572824f15fc04f85f7013a1b742fe85d3037e049c3ed87fd0b1d049e24986e50bee1ff48788625119a445c26b87a509ba06f48cd83d3018a13940938432837f1ff407f409f813a15fc36e85fd013e10240df84db0c461f6c2c78bbf19ae2dac60283b7104220ac88b830b07a630f416d81c0837f174c37781bf0c4a233c416863d10420942377c5d30dcb135c0eb813f07ae20da04fc4d7013a15fc36e809f092602742bf84db0c4610241e086dd0fb6163c5b582e1038304fc37284e503820cbc4598d188dcb0f6498f83fd0a3e0d3c42886e38232394a36ec5750811027e2fe840909ae174c0eb813f0c4a20dc46683d307ae0f3c88b81bd018a1394219809f0b8d1b3e243836d203d1b360a0813f170d1b2e8a593a8894b22bc0c684a48d930d5c09946c386ce366a35ec2c516290cc61e683308577036c15d4337a476345a044c61907d6365493790d303261e9c1db8677103a022419b42bb85b2084c15d46b985c64d7a357c34f10391a8663a885116d11a7e1b08a9c81c34bbc070469d8e6e44da34cc591204919d62ba81d71df1198e17189188be3501490793de80ef035403b45df8fea17c21c7c7f1174d0ae60ee8a62843b1fd459e409d813a072c10e407780ee0402015c3c307d21844015918684bf12ac85d421d813a456410e425d8afe0edc77642518fb6198a10ec21d0b8d00ae15c825d0ebe1d8c015838f04be2424075807504a106e62fb93ad040206e210ec21d013a456424945078fea2e62249c7f50a0d083e16d820e843b027410e93410825087604e821d268202720e0c1d70ba613941e781c0843b075c1ed857f0c2246743e5875514ea08721dfc7f1194906fe0ee81d7160d062e0ee81d715f9027604e8493037e062c1df8653083d0efe1df861b0bbe00ca17ac3df0c22465c0a482ff03261e9c1db881d23221f2c044875f05ea0e6a2efc2ff018a0f7c3089197026e4ff40c985470f4e077452e8a57079a0d6c33a83b7022e46443e582bf0dce02243aa92250736217c173913e831702742538493013a06fc0ee81d70bbe062c2fb84208bbf06fc2eac1d70825168e0eb81dd0fce2c12249c09d0926168c195857e8b4706fc2bcc1d709af1f6c2bc4493813a06fc0ee921303ba075c2538b030fbe2c1a1dfc1dd14b106fe0df83bf0fe230c21dfc4d70c2202740df85d30b46062c11985f7077e151c2c185df0baa1a1c24987f118651a1e3f88b1a8bab136c54b43bf8b46135c1df809c8b4706fc2b245738f82)) (q (ReplayFast.packedGroup 6 0x6d400cc0151b7e003e00a800f00322f7c5b782a307be2c4c4598bf5023600ac5e983cf027a0cbc5fd86110f961d541ad837080570ef435c4019801e00640aa802b077a02a48ac818100ba1eda100c13d06b6092202ec2e300b900ae00c81ef00320554015800e836f15ec203402b87be0ef430a93bd01521f2c37987b70c861b7a00cc155001e00545cb81b7184a00ac00c8cb8805700543638645002a32041008cc70df6036c16c802a840304f42bd832f11c2102c66088390b52166c291889f091506de00a8b9702aa320409e800f0f4a18540db8277198e055c2bd832f0816330427b8de9103106de00a8c81027a0f3c65c842d167636241008cc7036e33042ec858127be044c64381850b42209445693f127ed080619788b31981055600783bd0d72080400a8b97001e0ef400c827702aa30946638b3b07a6137441c882d0b3a03846604201802a32e400a815504022cea0aac00f077a17dc04d4153803609840aa400f82a6005413382bb036a003a155c86d0a2d003e5cb8c8106a604f40078b3b02320db479f86ce801f17cc3d2800e84cf005415d8153002a099c0da8b9702320aac00c8c24855717cc3d283d30c2a11f427483610c66331c29e8767051a12ac06a84c50142127417986f10e4e1142133c1b5002a054c2f987a51676003e0c883c3015e0d3430a847d09d20aac2e6840d001d054e00a8153036a2f7a0a9c01502a60aec13381b5172e32e464085e1085a0f3c09e82111a7e3092133c01504cd0aee0da8c5084cf06d465c8201885a0aec6124153802a054c100829f275a4fdc33586df275a1ad49fb866b0bee064430a87c70a8639ea100c01502a606762fb83c30135054e0da8b3a802b1fcc00a820080db06341e383a105d2046422f87551b66084443b88790b3e20b4436837b2282067201ec3c707420fd4133888c802b1fcc01e8d03003234f43f9803d1a062ffc61a8685002a327c22d93e316c6074412b83c907420d6414e888b222e0ca447080c5051a346a00ac7f3007a340c2f9835f176e054c3f9835f176e064c61a8bff007a340c730861900da2d8c0ed8363002a0a721afcd3d0fe62ffc61a83c903aa0d8c33b829c81c33a2c3a2894904360382133c18d04cd09a606c861709d24a940bd922a82a70f8c06c8617038a11f427484cf0296051c91580a102f63662036c3bd1f7a1e942f98193158e173417583bd07c603640e293fd09d2054c267924f028e42e4066826923be01b407e4015911a20b44ac888f104e0f8c06c81c527fa04dc00a862318ca15ec12e426782320ba41334335877a04b48a891bf22f10ad623e82b4860b0fbc4038660860712b420b848100410ad625581ed8c1e13a4465922b02f610dc0f642778c2217cc3d2847d09d20a3425580d5014249a496386d10c7a1322133c86d105a06840ce8303060a167c13a826704ed0a3630885f30f4a11f427492a5245612ac44b843701424b1c09c81350a061bc414640198c2a036c00c421b8da21b5404041ed814249a204dc7b922a219ac04d40d786c60ad200cc6fb003102d624280b4807b34f40f687f3193e0f1c5ff83a1007a2edc1f68d891cc22d8c0ed88210c6a20ac3428875186a117c06b8755043604dc6d98c6f1166092468842018fba34920f6cd3d007a46743f98bff176e346c1d083631cc215ec5b185e103b62084416888d053a30d406b821b026e136c93c835e807b34f41f6803d1b1207b43f98c6f193e04f45ff83a103aa45644598c351a220a742c09279111e392c5b1403d9a7a07540d983e507da185401e809b0f9618fc32080e71a7107b61f68dd907da0bdc2e8836d06ba0f2c0ea818f03da17841c58e1b0d0a4564231863b178907b62e882f7091207543d2833507d21fcc0848b630c6e06441e193ad27ee0fc468d82010cd61cec6cf81ed15250cd61ae82f70fe607545ff8c35066a07540c78109218a118a2e8c3cb0cf217842e886751a7919e633c8d3c8d0b0b141608bfe8cf319e43f993ad16c519e63f9809b16c619ac9fb46779116445c26e86758fe6391a077c64301dd19be3df8dd888c730d45ff8c6f08c6327a330c3a71dbd196e1d390cb0e6e3c2a328d19d198d192e865937707dd158e5c08b9688b72e045db41438ac6116c0a1915089db369c04d407789da01da194d1170651191659d8bdf085a34ba31ec6f3017604e409a80f28c770b1c31a4637865e0adc1afcd11116631ba157cbbb194618dc600403d9bb2456404d87f317fe14c461a82c1007a18d435f835f055e31ba31bcca1104118965ef809516750ee627c856f0771188e6868ec518d517f693585d50dd5009e27580268503181c3d285e9068a0a0469545d5a326351c25d85550c61168e1f7937721a9009e2179201004d115e27c845680d3364c06c80691e324aec947449b8a92047a24ac3bd0255122e047849488d34ff413d41218776235c09080f5035d118e1e4835105d21d2414e43f3a4660ae631682818966152a131c2d908c508ce1548fdc834f1d3414041979a8e182c8c987a7032217ac0d382cd250212c49fd418b8842022404e819703ba0ae40c5849b04c619420cbc0890bbe022434b84690aea027404484210a7e122c1198619032e173c22f86770d2a196c3218e7b0ee2050439283f324521a446dc86de88d302740448572846718640cb85cf0466) (q (ReplayFast.packedGroup 6 0x38ac7de915104361b440a987c8825b14d430d85830b223b52074c0ab013902e61de8021015606442fb809d27ee4eb43a1873d01a20f947de827d0d6e02e40a683110669034629a861b116616442c181571da9027e04485de813b1fc428340218156088c010848907da027a010c223004207d42b985f3050e1022010c02109120272010c24b03ae088c125825b041a0f4c1d880ab01d20084459857e80430ec41e980e9013a13a423e860f0762186c2bf87a50be6085c9e787b90956035406886d50da21cf403a8021086a35ec207812d237e165c0a18673247d03a6307809d12ee0f7c0e4919d01d20b442be81c081d306041ef87a709d217b40b792c701d210020e0c7e7016e0efc08d85ff069204f441c883b190e20b4413834f03820b841fe425b8446171c04e86110392107a125c22301560e3c26b86110392104a111c30f04461042053c3bd080a029a111c09d0c36116413b8492842f183c3d285f3051a0ad210ac60f09d24f4a106c20d0aca10cc107c2a303df07bc0c5420d8fea16b2102c043041907fe58482c7163502ae10281ff0c3202ac3fa818b041e0724104c7e70411083e3f88c5284131fc463a420583fe02ac3fa8d6d1cc214720ffc0ab046907f630b83b5061202b4713419d8fe22cf2055c19d170202aa0e0c1dd0afa046c2ce818506b62f5a055c19d03fe02aa088c2030e7d02de3f881c0815706742a3861907d6365405580b70c3a062a05bc99105ca186c05b8f01040a22cc22c40aba4de264417283eb0156160c780906b0aaa4fe2055c61907d61e9c0c9809d022232bc23e85f5015617342ac845e83db1d6c55a419d83ca08541de819c83cb0f748c1419d833a10820e2c3190e51034e0698e9e837301ec08141a185821af20cecc370925060e0c7813d030606ec14c8297277103b61e580ec820f2e0411140f380061162076c1d508ed02a68bd841508fd026e001822280e73ddc83e81712009006e7c28f8308863dea00cc10723bd000e001801b0032129c00c8b811bb1006600c83991bb2000c00c80731b4e0b7c0fe83c122a21edc1c885390b6216e439e825b0f9a1f2c046c695005d01ce001801900e64dac10688b30da6023404d80750a2608340ab80a919821fcc688408d80060b7c00c81fd00e60f0436986d7013602340ab84df0c2204d4079831d06e60e1c17683411b023614126408d811a164405490250af63432046c0030da60232054c591204a15c4203409b826e000c039808d171501ce00c800308ce376400c84ed000500660da8dd900324e4c00140199bb2006404d8c25197206740018c81199e2cec2f0836d00e62e04104407398a22cec08c83a705d20f341a983c103420bc4415882f198221d443785ef0fb224fc28b8cd3198e1cc427e87bd0da61b5c09a80a900e604dc6a1856909b502a65cb813d1c3631c204dc019013630346208c6f033a2c940ed8357058a000c1b682df20c9026e04d8d3d17023bc204dc19d00320db41ae80030366075405480ed0a2a34f2046c60f0dae04d404685972806158421a84b6811b183c21785670b86140c09c8482803319bc00c8cd3184a158c6288cdb03660f4c0ce8b3b041a04643198650803306e466d8003078234f43f9867507ca18548ce809b18de2edc2bd87cb0bde17dc5ab80190e5a04bc04641b980060f0469e87f30cea026c63780d70bde17dc5ab40ed825e03b47ee918f1649006e05886d9003506769b5800282ab0f5c3ab8bc882931804310875d02821b2a078c3a510da09943fc40ed825e2d5c7ee40a99716055c367408d8b22400a015c0a10605006606c81c4802b04640c2801909b5000e0158003002a0e64667402b800600540da8cce803717cc6cc400380060e640da80038006072c00a8c25015231440158c810036000c5ef80d91b2603b4663808d029203c465c85f303d903c65ef8b3b0756189400785e110b220140d288b31bb903b66c9813719a6309437486010eba39c4482890710aa45349d48cc11d161e4c1348b3b001e32e2054c003039600540158c8105d20d4c5ef83a50036334c1e887a10006309416182570dd23c446638613015232e42f993e31676063415380c5038e05240f640a997be095c16187a10d8e0c345ef8b3b0c4a06348e8402b9772000a00dcb810005003e1d593cc800737648ac801500362f7c001820907860a8461280f104ae2e5c64083cf04120f0c150818f198e180c0078c510f2609fa007c3a505d2003a00dc003033a0822007c75b028215ec49f887710f61fe445e85ab0a81000e00184a7001d00662528822801f37645c08003801e3934001800f1c9d000e3ec801901520b6c015800f00361e94651813d06b605544bb8b670756092468a8e8b0d7e000c076824a82ab328c1ad82db1a0a1b1c001820f16ce0eac15782491a3a34542f78e8b0b7a19b436f40a98fb2003c00c801b0056443461c8ca3027a0d6c054897716ce0eac12488b31a2902a61ad813d1a0a10b45b385f70f264f7c0908d15022603542c0832f190e34742fc8437037207949d6408ba336022c8b788390ef60aaa00dc0190056085c3ec801900560d9417583d9076e003c3d28c390586095c1ea866316ce0eac2168d050be6006c41588530b3a34543a28e8b062e1afc9ea401b9872445c15284dd018a3474465801b03d9017625785668057) (ReplayFast.packedGroup 6 0xa2e0108a66850f00846814281804233ba13ec0211a4909e60108d2684ef00846764269804233c2132c021159909462b483468477008463785eb26ca2a920f0c587103d06fe0c9827b24d60a0437541b98fd22b02093c12708f1054e59e81d51605049e2c6934c81f7182c134863081b31fa43f98b6881ab06740de40b19586004600881bc80f7181c6c980d90a4e18ba008c1bf0042334409382651996161c0088b811736094442b8cd50f4e09dc41788af00f608ec06a8be10162106a06ac02119a2049c1328ccb0b0e33140a98b3f0bba046c3038569001e32f42f380d50142065413c407b97022e6c13b882b04a2218401d802100f633441328ccb09de054c59f8b811736073c1e981b9020603ec5f088f9057e031412b922506521b9c0f041b985be06e2128c83104a209de0108cd1024e09946658587198a13bc0a98b3f039e067c2ce808f17c20b7c0dc823b8042334409382651996161c008828b04750996010801119a214d41328b9b00d3183427780690c5d09a62c985e50c5d099e1b0801484cb00840088cd109de01640ba93c1198a32f459f87ff04ed097e3a382eb06ce080c088831b073a171211dc02119a2049c2c380110835078629e8c84824f00849b38cd081eb162c303823a8023097c0108cd109ea332c132858d198a099c5cd813f04d232f400880f5167e3a540e792171bd6049c81140f5804200440898ccb04ca33442c68cc504ce2e6c1348cbd0bb204fc27c856909ea17ac9b981e10dc203e428688b1114609f41dd8121035e03d4245427d88ea1df482740118042332c1328cd10b1a33141338b9b04d232f427a8277167e00449b9823703c21b848fa8c5508ea047480c4277839e046c7ef8dc7024d09a60108cd1037a182c4644267970206f2128cb811735049e08d85dd0ae213e4301818f04a2049c0cf42658042305466842618b020d1a12fc02119a213d425f415380424f0466840f58042334423d860902a500460108cd10022003456180f5007e46e20cfc1cf033d096e20d92db006a3c9a12cc3a322622562125d015201a110c80b4233825e08ca11bc5eb11ad026e010809a846b0f2c5d940f3804203ca115c7dd16d5088e3ee8c76843b08543f48c74842b00849b88002841f083c5bf87331709083e39a85448413128c96d41ef98ea07b63ec8c7883bb1fa40ee41e199aa2f843638cbc833b1fa40ce41bd837a1f643ee8cd4837b06f466c41df8fba2efa08bc021022e2afa0eec7dd18f107660108aee83a7008453c832f155d07360108aa2837b1fcc69441b58eae07b20d0c7e5173106763f2818b8fa2335a09ac0210fca2bb2096c0211529045e01087f315d9038601082f7036902e60108af0816f00840da409f80422afa04ec7a504bd014608e811916b9008604e8021041e0142010c0210b8d00ae1a8802a813b00842084089876e0be2028c021083d00ae1cf8e7e804300ac02880210112082411a82a303160724308812c81130144044857f08420edc4bb85f30d7206f43dc809d074e214408c873105d20d4c75e408980a20b8c08b805105c60f7c8aa8089013e02dc30880e110a21f2c174835310561d5443a8917082608dc9378565026e0cc2010c02105b602e2096c7f118d902e605c8020813f15fc8ce8088813b13943ef8d7c81131f9c01581cc80a3124c3fa805100561fc4111808880a300ac199919d013e014412c812d013a17fc3f88583043a08ac6cb412d8c36116404f85f305ee00ac199845f0ec6034c04287b5009a016a069c6d50da204d2028c61b08b24f8c3f8819c8057186c015805103424d042bf40898fea314a028d15900571fc4028824b037a022411a802b0bae15dc1fd84a709ad014601580510b1e00ac044824b016e159410485d707f619ea028c0890056092c02881ef04110146015824b03de038405b81dd0bae0142015c7f10fea00aa028c57504b500ae09680890a22092c2fd861b18a62cf461385750316175c21183fb04b613545cc8c830342064c2f9824b167a186422f80c301a61d9410d83b90f6a0854028802b0a02502a0cec1dd03c22cf2096c24b033a1fdc3f181df03b204b45c08b6a833b092c13081d30339098604e861b17020682067c0cf04bb046408e8b3684b7050428f424b849609644bb82a30841096612593e3013d092e29f89770a21085e2d881ae842b1fc4661420d89d20962015c5ed005508162ed845683ff076c12e41f58bba36d20ebc60127cd070627791fc8343124c6ec40d581aa0852044c2f70111008617b8020824b0ea4092411f823e1f1a0b7c73719f905b616d90c082a7035421884ca829b025417483550cb5051617483550609050e0d081fe825b2c0c0ef8b9881df204c14d40e9865e320a070c7f11b0d02e61ed91148157110487b402f85de00ba044c0ab011202e2068c145209902262bc91ad03c2075c30d8ea3040a02245c840b981720ec41d68021041a02ac05c80e10afe14fc29a80d1027e03a42f683df0f4e14fc0ab8de90c2a11f49de86f70de603bc3e540e987be0f4c168816d1791038605580210a6a055c05c80d1027e15d430d88b30d31034617d8413116614d430d859102ae15d481281410fe22e3205cc511017208b404f40b98a22124c05580b9004203a406883bd0316038430d80d1031617cc2ba83e5077a1e9429a8591025a))))) (q (q (q (ReplayFast.packedGroup 6 0x7541e580850c6603fa042c03915821f748ce8af480830b842f4938080570f0c05c803915820d740ea83cb073e0b840428adf023a16043ee8af5008208fc11d8a971562321c01582e90b4a060a042c039158206dc1e1804d01fe0b8401c8ac1017201049fb823f010a2a5c39d8ab1005606c44ca404d80722b0405c82e123e620ec43c8da90fba2ac411f8af4807300e407f80b9009a15ec1b082e1009e2bd41eb81b300ba18cc04481cf15621dbc0ab8a6908ba034202ec11302324f7c534404d85c2013c57a83b715be052417c8ab080730b8402a85e9279e19ac05c82f70c0e00e40e783451f9e29a4026874f274602742f880e70a06017201cc2e10c0e17a49e7803914d243ec78a8395059900e605c82e1009e2bd48938ab1048a0f641b083a705c201542f483b705ee142441e8249009a4e8c173813700720da41a540b985c2069c05c8af50c0a0f5c05e81bb15820954558818115e601543a2825115be29a408d826084a30b8405e8255156206ec5608055034e1d1456f832f01fe181c05c8af507ae181487d82cd0226094212ac1bb158208a617d81a6837702e40dbc7dd15e902f60ea80b915ea0b8456080bd00aa085a05ecac103760b840db860701722bd41eb8605034e0bec55887590fa21f0c57986e70f4a17a49e78d2b068a073c53481911e2a3784a0293db080602f419184850a9a134a0ddc2e1036e1cc448288ad1f9e2b7c0dd81cf14d1085e3e88af283770b8430390fb059a044c2b48228836f02e457a80ff0eae069c0d982fb15624b2c3b7818115e6055c0e7835b14d237848214181817203163e88af48173069c1708217018a06dc0c08ac11a8e0bec05c41b18a260dca062c217034e0b840dd8a690bd6065c1dd8ac106c608ec3f48af300824eb43a2873d047e2a5c56f8ab10b020cbc06280ff1076445c413888b030a061c14e811300de2a240d88283050a0dcc94486ec84770b8409e8ab1047e07f20ddc1bb047604f48ce8ab0847706ec0d3823b05c2058c122cfcf15bd06ee10b81a701fe06ec558832f235a2b7c560874503f906ee0dd81a6842f069c10b823ba35a2b0210bc2e1034e07f4105c5e918c506ee17083e5092a2bcc8d681b8836f0b840c08ac1032e29a40e785fd14f5060617081db03aa29a453d83bb098e08dc869815924dd03160c08ac111c203fc1e782e1027a06ec06281b703fb1fa457941b78bd6182c9fb85130176047c3e385570b75060647080ff05c2013c0cb8af314d20ebc09e835b04922b7c0c0801d0bca13f42c38747159e14cc2c281131b5906a60018107894e041a03dc1a900f601a20d4c003129d068e3b993e109ea164a03dc4ef00f618c20bdc3a303b649e20b1c1db0746352a0a5c29902962c3458a81631632013c3f28b1682c71f6458a414b8fe62c52015c13d03aa00ac313888b0b4a3b420a3c3d3179104963ec87e5180d043616b82e3025a049417182d715320b8c16b804f021a2a6a09ac47d09ce182409a410d8fb2043209ac20b02f6133a092c7e50219048e08c88b3034d043616b82e3152d041682490eb02c64042075ca850db60b1c14d86c705c1032609f8141171902e63929262816704d40ec82e10fb20a8c05c40a585c21f6405c401f87ba1344082801f0656028e09a81d880633ff483781711ed1007e25380a522da296c00f80c9076a07f430b8945006206a200fc0a507ba0ed400f82b30166085c8cb401f87ba0ed41ff83dd26060ed41ee80a5003e028c25380ff0396041448181590346018496981d906ee048c2e782ed025a043415a83cd04aa15c4092836b0399032605284a707ba0ed4159830925a20b248cb401f835e007c2d88d94814b0f7498181470296433c0a3814b014a04140d180c901d64a341bb9249036d01ce039823b1ea605cc79d423b82ee05f47f241b78b2206dc0ad836504760c0c3a68f8d02e24052075c14b020a037407580b6803f06a40d79175003d00c61ee8e270062465a11dc591036e0c0c122410d87ba0ed40c8823b1c4e465c0868031073616dc969423b87ba0ed42d885bf0a5e4b4a117c46f2379088e5b88bf7065e2ff210ec2eb07b20d943b48d5e834f0a840d38b83043a31d411181bf18a5088e11d8c67034e2e0c2c08363057a31b4111830d164e0e8c3ee9279045e31da186c21d18ea069c5c182a1078639840718c770642310a111c21d18ea069c5c181db164e398411142bd86c608ec633858107da087463a81a717060af40ed8b27061a2a9215ec1a717064ff41b68c67043a31d4150848f0b160af42508b26857b0664783423b954a0a840d38b8304763674630423b834e2e0c1509051181e0f24306821d18ea0d8c2f487dd0c5a31dc22e83eb02d22c9c5e581db0579087655281a717061f445c08c76834f08ec59381cf154a069c10e8c52834f0c3c1508aa5034e31dc9b887d118e9069e15084ef0c16013c94088c918ea17943708775034e319a187c311061e31d2188c2a126e22a92187caa513321f4463b402180422d5a001c02100050c1601087828607008468942f3804234d2177c021257d0bb60108aae85c3008457642d18042348a163c02115a90b1601084e28577008464542b580422b72157c02117510aae0108bb6854f008453c42a580423192150c02118dd0a6e0108a8685330084589429780422d12146c0211649) (ReplayFast.packedGroup 6 0x47fc0fc41fd85522b8412541f993061934323876d030107ae2f2920a83bf499c0538397099a48040e341bb8fd24f62031c24d04a60cf403140dd80561fcc3ec8ac4814f01fc0f48613014e17248e784d300fe037427787a50f4e184c8cb80d51f9e06ec20083ff05ba1b841b5812f01d60aa46ef40a780fe184c8cb80a703260e6c0ef85b5240206dc1ff818106d60d0a0efc07f03a347543099197038f01fc309819307e506f656887d115a506ee2f583e11521029e06180a701a906e69009232836f18a42a54181a17a18b2053c613232e01fc8ea85e903260ae4053410783b60962053c54f00fd027e097848706da0aa47fa409b82360a9203fc07f020e000c03fc5350136027c3f9807e813702dc04d81b70006029c0c081a38fe600aa053c1b7014e0bd404d40a7813606dc0d18513014d06de0d480a2834b1f9401541a38dae13fa04dc0a5094e026a0c7c7d90055061e5a587d9168d060e36a81f883032e0404f416986ce08920b1c153087e3e2a0a9c01b0156112421e8f7e8157113422580aa82931e9c06a401b80363e0c227844521e5050e03d8276828340a47a981611fc9048e81381611fc503c609f8ccc81cf054c0ed81cf173103669b880d480db01b468740ad8fe602b2068cb3d010e2d7a065c39900550176143805d26e200aa044c3610c65017668382d3011232ec02e84a70055031619393a880bb0a1c0448cbb032e2d3c6a38755009e341c5d381cf018a069c135882b10ea245c649919d1a02180c09f805c818b0a1c0448cbb032e2d3c5d381cf009e341c1d7802b09de4a0417d85e51926080467d408980560a1c0448569018a034467d85871a020d8c06c8ba70196327206cc7dd17023422068c0c50fba34244ac882b222e034468091f317022e9a068c0c50746076c3ee8d09170246745d38201192503163ee8d0901122d3c0438d010fd20a1c9b985eb0c16341c14f81eb09361f1a044c0c5050e1dcc04440cb8fd2048c68340c58fba342205cc3a307cd02263f48d0680df046c06b406d80da4dc403680b9010e03140d9853503a20e8c06b811b0af60d8c09f91f301da04643f4883b057e069c68b882710f2200c24a820b030e0f941f4873100de3254619875b05821b243ce8223040e0222062c0cb170203141f687e926e206f2065c0c50fd24dc45de4039818a032c01c8bab160615ec0b187dd03b6256408d80c9177e0ee441783e5034e22bc24a8205177900e6068803902c61f7409b814124de0f1426140d18fba2e0468c40cb8332021a062c00305560b445c080bd8fa209f2043c02b00da00e429a83ed0056021c084815701920d5c3ad80bd160603143c981a706da410c321876f0a562ef490f87352081031629a87e9177a068c0ef40bd83aa035c15b832f0226069c11b80d911662d62043c03900564f0404340b987da0352056c7e91779021e58180d70af60d8c3ee8b6b07ca036424a8087013b069c08e8b58810f17941f2860b0f4e075409f83cb062604ac0b487cb0d020e741c0875501da15ac0a184f70b9a1304131403980562ee40158087170200e4084822b06ae00ac5c0857b013a1f7468c409d8eb600ac29a8b810ede0fb43c9836d08ba43b2043c7e917021f74694406d80060bca01cc7dd0a121fa45c08b6b1a524f8c13f402b80fe021457a82e1005629ec01c8af30a6a09ec036408580722bcc0158a7b05c2398453483eb092a069c03f853504f62b040268adf03b60ee203fc2e100722bcc0158a7b00fe06fc560407f805629ec07f93fd15620b8401c8af30bd2013456f87a50c1a064c1f68581010a29a41c994051cc2450c57a8759013a01fc229808713220b942a585cd0ab2437204ec03915e60b840158a7b010a29a4a02804d0c1a071c056827e81131a8c53b408587460d8c0268adf005629ec0ed82490fba04dc9378af480db1f74560404d809a0b8401c8af30bd200ac0658a7a809b0b840158a7b0c1a161c07f806d009a04dc0a084e1156101b6170802b14f600e4579858704f62b040ed845d14d10136170802b14f600e4579858704f62b041b180ff0ad218340268ab107c623a453487dd15ea1f2c24a8755034e005600a859909b50136170858701fe00e4579802b14f601345348e6106422bd2026c2e1005629ec01c8af30b0e09ec56083630bd21f7457a891111662a2403681a6807306e402681a70e6a00ac53d801f14d204641d785e305c249ac3758061026e1eb430680391562145c3e8886b10e221bc57a8875100a23ec8c88d4704d606943d886950eaa023c6d983cd152e0ab49b68a89150a09bc2f3862d0aaa45d48b388fc807301340d38735005629ec00f8a6902320f74170926b0fa22bd46a3833f07fe0ecc54486ad007101368d680c4807305d456b402b80562bcc0dc803901fe04fc30180b905c2013457a81971a8e29a43aa81cf00bb15ec133404d8056085a01cc02b15e60b8401c8ac1009a29a40cb80c4809b0134558813d079e00e4560802b15e602e417081cf0bc6046410888110eaa18146a38af4809b00ac579919d0189010627e8505026100e60fe802b81720bdc1708039158207541ae8085009a01041b68587005608ca026c085156204f405c82e900ba00e4560835d03aa0f2c1cf818f036603fc0ab91f301da01346f58839078203c454440858172017401c8ac106ba)) (q (ReplayFast.packedGroup 6 0x734099822d030608745f34133a63e05b416e8a60825b1f6467040e3814e05b40c3800715a2187c56440a785f646b40fc812c8123001c0b6818711122e8c1358b7d273246b45d240078366001c0278091037e4e6a048c1b3000e0154398804f105e22bc415911702da061c07188b3014e3394048811b0bba143c2d0919b0301029e071882b222e029a071c1b3000e013c0ff8c5d0fb2069a06dd3710365001e003882b222e04cc0b380e30fca2e8441591170266059c00380e30fca06cc8ac8c2d16ca036a071c1b3174645646178b6501c5060617d81cc82cf059c09981df036504ce00381ff105e209c0c083df0266316c67183b105f616041ff81cd069e0612099c1330302001c9d081990fca33820ccc16d030e0ebc41788af0366046c2c08201040a0734277919d01fd04ce0d98181000e20bc41386310ad2164c8ce81cd06b604cc0c2c16d030e2e8c671813d21f904ce0d986310b2606048ce81cd06b6351c2aa85510eaa001c3f28ba1105621d409e902120460bbc0994181800e07fc0b6818702ce2e9467b8c5d19ca0ebc17d82010399059e00381ff1056445c3e88c5b1746029e17d819880df06e49b74007905e209c0d9860d040e01bc31786310bca001a037c1b303fe081c4178827014e001c7e7806f025a0bec3e88c5a800f15a40d9926b026e05b40c3859327fa15540e6800706b61d640c2811b19c9029e0d984ef105607fc103926b026e183445b862d0bca029c037812d01fe075c17d8c56814f06cc30686eb014e12e40c040a783664ff4306862d0bca1704277926b07ba059c72c821707664db46b780a6842f05b453080bf1f4a1e2c7d342078dd649ac2ea80fba326146c07d41ff83fe20bc4378827036605b40c38217040e015439882230a2e0732111c1ff036620bc4138217040e013c0378469273220ac88b855f0fb2339a10bc1ff105e209c0d9816d030e178c3f28ce706c215ec31c85d3026e49ac5d04207836605b40c38ce90af618e409b813f24d62e8a0ffc1b302da061c417886f03fe073417881cd02da061c28b87310e6a01547e78ce283ff06cc17b816d03f2021c097836106d23f720fec18f15a507e67e781b283d31c1c7f341b983724d620e3cc590fca316a0d9c2650006071c1404143828606ca0f3c0ff00f6339a0efcfcf00dd05b60ef816d159d077e9e080cb02db077c3f2816d0501077e9e081df037202140cb8ab683bf4f0404281df051e0b520efc7d927822b4a0dcc7d9278d02163f981b90fba021456941bb86c609620dcccf303761f740dc93e119e906ee27781b88333354c0e640e39f9e33a206dcfcf19cd035e6178cb301b62b42043c11321f6079a037c0e3196a06ec6758087030e038c65a806901ae01bc5d282690332169c66f8d9d15a506660cc8c5d01ae09a40378ba50af620bc41381ff127604dc29d81cc8333035c13485e907460ef445987b919ca1cc42ee8d731b85035e08c811b033101be3f480d700de33dc08c819999ca22cc62e40e3810e061c675857b00d209a40cc8c5d02320e9c1b080e3174a04fc31986391b5a0dd44128cf710da37c402a419980d20bec096406984d21f4c0348ad281c709a413d936e810f066467580e30fa6007c5698cb500f6021a071c12d01c632d41da82f881c706ec67582690786038c5d28e4901ad0766658807b156d026e7cc8f1f02ca3e5a010c02101360a320e8cb95039e2ce20c3d37516660a5c0e88b49009e061a0e9d2e5176907463f28b46839b07440e68c8e83a32ab49b882ba839b1f9464641cb83aa076c52a41c98b022aea0b6c00304c904b63b7800705221d5c3ad8c90806700ac3f2812d022e00cc14581d90196029430881c9058e072c0b6829a8397045c7ca80a4838702dc08b412d814a045c09680b7069e390408b412d822e03fc01981c3025a073405188b3056a0bec0e9412d81fe028c019828b03860a9c08b83b7065a04b2019c1c3006504b6096810d2209071e3f280ca838706cc08b41b98fe6032a0d9c1b306d602da0d9c3dd034a3b640ec416d885a4564096414f829e069a070cf5f0a2d02ce0d980b30065032e0b680e1034e032c0b6c0f30055058e1b081a682a73fec3888ffc81574d6467a401b8036054c05581631ef9036e27783db05b610041c0840301b61c2c0b641b7841e073c39a873716b5014608c811d00a21f445ad415b82ca3cea0a7c7350e6e345a05ec7e5017905262f48002819f073c2e940c38fa22eba05ac5e708fa089a04fc7a5029102462c08ce4801b01fc00681c31cb616cc9ad400d801a02440068613016a134a013c0cf04ba2c72006c07f037213449fe81cb03be053c1c0837f00fe064c00681bf077a0f0c324899105ca027a006d3fd001a072c0e39163032601fc0a783850c26465c8ea84b3036e009c0ef81e90186007c1d8812f22d6461401a815b07f20932061c0c301a9071e0c9807f029e0e14309919723aa12cc0db80c309a2077c0e881c7004e16cc2f585e90aba1a3c06a83b1037a04bc0fe41d1832601fc0a783850c26465c8ea84b3036e030c9fe81df03a216cc2f48e590ab9074603f814f070a07420efc14f070a01fc0c981eb23aa12cc91b409d834e046404e414f8186029e03f9267014e0e5c8ea814f00fe03542f481c6829f01fc0ef8193014e0e5c93391d5096606dc0e5814f0c26) (q (ReplayFast.packedGroup 6 0x17a035c025215a002472180db013242ba020c17f20a500fe760802580d611940c28f5900d600fc2c68183215e00140208711216202cc5378fab004a42a4025867d026502ce22a806a808301ac0028183215e01047e4830501f9010603580fd026e3eac05990a3030a3d64020806b007e16340028183215e19f40258a6f2162195c0a4889311b2032c85941378166428c0c28f59008200140358183215e009422a90a90cfa012c10f815d2166202c065c2b1266246cc031833b026e46ec85b40b3830a3d64002806b030642bc33f804901963eac012815d101e493422a88a911be42a40a18149043e123432c88f5216642c485a90b70d6602ca065c06b019603f622a90a8819706140c18f59009242bc33f806b007e163453790b10cae05243fd88d88083429c0c18797215d00fe035818308da094c035846d1eb211548548183215e05342c480cb01fa0934158933100c60cec1b3902d02c23fac01f80410b2903f60028fc9002a0c1407e871114de42c2065c183215e001497880ca829b01ac2368f590b2214a40c0406b830a060c1268183215e06147ac80e1000a045c85480091c861c14035902d0a9a148424f87ff029906160c190af24aa1e2485a418383063d644348feb20a6091c0b990a6830721a40c0cfeb02e2414a099c1331132204c0ae414d82c23faa0a2d3c100a104e67c8910301e643e2095c17500a102260e78088823f073c21640e5a6ce014206bcf85091a3ca2069ce3501c9030e5d580c30fe62e4a061c0c317560abc02787e51759030e0618215175900be040802e811b1c9404640b38d2a016a001c0031572118400a4003800603fc05983c3077a0f0452f8a9d0b462a02059c5d9002a000c07f84f90ade0604095823f07d62aac5398e01117222b42854003800600542f485090c16467455580d314be39849d682d5092200ac539866b07d2072409e81451572144c05987250f8a0dcc08f899105ca15242ac90388167144c8ce83130bd2182c34d813901661c9c1b684b1097a162c42480d7010e43aa0a2c4b50029034e00a919d155617a430580d3045a2a041d5862d0a5a02dc53940d3802a17a4305862d002a17a4284858b0931000e00a85e90c161ed400193f70f722a7452f837d07821f2c540814501fe46740698aab029a2ae20a2c0150bd21ee41e08a810c160df43e593f714be000c54e87b50c96051404a8aab04362ae20c0c7310e6e1ccc54e8003016105b606b802a82cf18c4028414988761aa20a1c43b058904de21d842a826710ec21440078b0a001a038c071000d04b62258006822f111c00340fb8886001a079c441000d03c621f800681d710f400340e3889e001a070c44d000d036e224800681af1a9c00340bd83b606ea05dc6bf01d502e60ed80b8816f073c100403d83b600f2059c0bb000502ae333822e8007082c00140a7892a000a01ec3570079022e0e78119079e04f405385990115029e1b080e109b61dec108405180a2032a052c3630d3d028e0e58a73039e297a048c7f30fb203c45ce408789b2001a042cb99027e3322036c06d198501fe5cc8cc906de18ca03dcf89211a05c48094031806201ec38090691eca05c47fc407ba0e23dac0b88ffe80df1c4438990688007000c00a4069829217a400a405f80be12bc0f5843880a3005407980b700a20f7c327801480a3005400180bd0fb209e2026d00720fe05c47bc400d875e0032019c1b501fd007e02881dc803711e400d8006802b045c00a83d903860d9401983bb07fd005605180a500660bb40e18117003e22cc32982a7056a03fc059832e801b09243c0830b1b85001e003808526f2021400393ed001a32d430585e9002a1f4c2928d510c5d00560b68187010a001c00a8ca90bc24fb402688b3189201a42b48587195a0d842e981d9171d01360428007195601bc0268c4880df0214003801519524fb42f4800d196a05b40c3820b0e7a12541de83e907ca0fac8a88c1f039a2e3c1978cad196210b40d88bda80d3021400393ed001a1dcc65a404d810a001c0068cb502da061c17883b9039a46746564015810a001c9f6800d08c232d2006c08527ba001e006800702861f4a006c0070fa6129c00680070fa6005407d8068802b001c3e981bf26d10036006800700fe1f4a006c0070fa606fc1ee861324da00342aa8d47037a01ec055400da6ce001c3e981bf05fe0c940de4007836602443758087000e161c91b84b909760032003c1b3010e179404881bf0c1a001c0b68187009a170400a8da30226029c037847d01ad01be3d3806e81af0f740c985190389029e06b80a7153d035e0b68187000e09ac00ac1b30122183402685c10ad206fc0f3926b026e05b40c380d718b60d8400a87550eae351c67b40d783ca0242026c1b3012206fc1ee800702da061c0268cdd0bc220843d18bed1ac6316a026c087014e1f9402640a7894e0242043c091000e05b40c380870c3e2b2403d8ce0810f021c0d98091037e0f74003816d030e338c2ce8d6317d9021e0d98091037e05b43a68087025e07a2048c0910366013c0fe80db0121022608c80888123001c0b68187014e09ac3d185e119ba3b146718361023202440d9808501ae0f4c0f0863319d1029e0e38399014e02440d980e3009e2b4c1eb86050366015439e86db000e05b40c3812d023616740cf815504c2) (ReplayFast.packedGroup 6 0xd1402840ef832e0142076cd2b00a103a625f805081c714ac028401d803a014206dc8c900a1035e87d805080ab015402840c3a7c2014205ec6db00a102ee940805080cf019c02840b9a6ca014205bcfcf00a102ae3b9805081534dcc02840a18ea60142027c04f00a1027e30380508137163402840958b160142049c60900a102462f280508117182c028406f89d60142022c62f00a100ce3168050804f18a4028401fa0de01bc83640179702062c10a8cd48003014400b8587013e139c028838d0802002c3d487a50f4e0be416e92630066000200bc017008a04bc045838d0f4a1e9c154801f110e009a045c0510f4a1d346f284ef15c101161c69183013d005e00b838d0016455404f40178f4a1e9c06a8017008a022c1c683ff08020904121816d1c62381c0b28d5a808b014427880448117014400b85b7035a06bc1c687a50f4e05648ea808b0b16055c17d80d48117005c3c985b7041206ba00bc5b7035a14a42db81af035a00dc065920f002e11cc3d2874d15c2022a029c05300a1023e9198050811b16bc028407580ea0052045d35d1c6d022636086c52361021e18d881703ed01ee3a3808c80eb021c01540718cce44f200ac01503462ae40c78adb009e069456c406b87d6029a010c021002a013c0c78a8c80b32b6453580951515000605d86e10001011600a85eb246613ac495403f807e002c0e04043808605f40b98f2e80873d8c0b88ff4807b002c081403980520572011c049008e40ca00dc02b0fca006c0154021834a2a2a00dc7f30161006603d8703006100463f48cc2801b3f7c3908fda8017009402893c105b2004406b800b001a0a541b1801a8023035c006800b05c6008c59c800d05be002c1718bdd197e16744178803115e21bc41583ab0bba046c4fb80d7172a00842b480511992164c00c8249016e1f940c4813b18fe0044048860b0b960f943408755014e1b9c62780e31aee198418381f303e21e742d484fb06f20574352870f0d6203ba010c051063e0082011c1d103aa076c57f40218016003406b82e305be014401182d90041008e01c800b001a035c15f803d00462bfa01ec0390032002c00682bf0796041c3f480e916c1006e3f9801a80730064005800d01ae0b8c16f82bf17e632fc06181d50796036c5aa8635025633e2011c0bd0fe608d2010cb9517ba332459c8c23023e0b2a00dc00b001a0b8c15f8d0f020e0342005c05126ce0144277812b00360174028858b0b0e10647e5802125ca4cfc17b82730c7e195420d802325b61ddc8c2801b05be00f401c8005008601c40b081fb108245a446d8059008a3ee4005910080b315a4050800b1f3e154c7db400b83c609d40a58093022a002a021d2e5000a3f2c3bb825b1f0e09d40a5819b1e9d00e6028858b0072038407880430aa6016424680b280b3154c04d8f2280873c942468f80807301442c5803900d500f600d80510b1600f406b82e301cd00f67ef8fe301c23caa010c0510b16161c13984190ce24cfc9728777230a006c06b82e3034e039c010803d1fc603847a3403d80424cfc7ef40398072422c09180f30aa6421a01cc17102ca40447e880f30aa6402a00dc7f305c603aa00cc00d01ae0b8c16f805106c60d8416c801916f6069c5e38c09189e13bc0958c4b023e2c742f592370cd209ca00cc2d906c60064095800d05c6332461182df17ba035c5ca8051196e047c9e08b3880330b64028801909de0d6c17183631826014425f82e31906006c59680431255006e17182df17a2035c5c38051039e10b40ba8c7a80330394028858b00320df4175834f0b0e074a00cc2eb069e0b8c028919d007a1b0c8bc8151007203542aa80510c0e17a400c80f70c5500661de855b0aaa014400d8239062e0c543a280188037093c00d84f5084900f68ce82eb06c60d3c17180510432088401e8011077a0c5c18a807522a61b4407c403d85c6067201cc5eb0241009602c8050801b035c171800d01f600340a280d705c60b7c02882bf06c61fcc05687dd00722dc40738bbf160622cc0d3803d171a172c01282d90a6100963b2876100a20afc31a80b900ba023c279821b015100360a282df057e02ac17180eb011204fc30181450a6a035c171805101ce034466b808b034e0094058800d00b2330a012c3bd116608fc012408b827e180c2bd808b04ce12a46414089828a14d406b82e30f7e1f641eb80d501ce03440448155034e22cc66140ab86c602ac07640fb973203ae10a87e5002103a694b805081c7313c39b8cbe81b70c7c02840d79702014417180d8819713bc028409b813605c40af8f2081670504059817102be3d0a059c15b1fa502ae1d183a1029502665ad811900c331a408d8b28804304bc2138fcb0eee106431f80210132027404391ab00c2058408b870f014343fc87a91f720950266010877725b63f2c8c2842700d605c404e80872115008601084ef055101ae06b8f8e80c305e4071812d230a404202fd2db0eee040a017c2eb022200ba020c5eb00a100fe0d48014806b13cc2f3810102060184050860908fa06540874025973203a4661400980123d64012804121590026004846f007d00260288025215a00d485480fb215e1a4c05580eb000a125c33380091c8613cc02f80ff0a6e44f485b405f8c0e39a201ac0091c8601ac002805109ce00d420e87770c7e)))) (q (q (ReplayFast.packedGroup 6 0xd6c0758c828003004405b8011002e46743cc878d0f2e0d6c1b08029009e008c149800101de45943d3809f069e059c04a85510aaa152401e801922da004c05a922b1aea3562009c0750026010c0824001a2ca1d8c1ef93bd069e01bc01e84b10de6000402d91068003027c2a4802707fe0e0c000402380461f940d38d8f1831008e0118c448053004400b919d0921008e6c78c1a802f005c01187d9008e0d3c818835b1569008e008834f002e1f64023903127fa29f4023834f07b22e7c00b87d906c200449fe9031006629b45548f03017a4c7c4598d8f151a043408f8adb01ea014407d4017808e0d3c818802a8023005c0088046802f00443c68781069e40c41ad8361002e0f645cf82290fb21f94011810f05f631e2011c7e50fb200d407f802316562c1c5b6931f116604340a38b5c80471f647818023024a2f3c5b988b30c0604fc01d8bf880471f641d5804b00662b8c4598aa8802f005c65381a7193604243e88601194a043c45980c90076325200bc7d9156900460088017009e0d6c1b080230fca46b46224023a35a069a00bc3630022121c00b88b300d6022c3c6878106b631fc5c38c7d0d9a180c01d8b2d0052124200bc36306b632143f28c8280234564008801700460f9499b87970092019c07e80ab005a028c1728991018641b42388070805b01a4045802c8023005c01183e5014e00e4175808b0d024cdc3b087990f1a1e041a783630022014c02e87610eca01341f280a719aa33240428b3d01ce309c2f1802f0706015a02ec7610dea037c109807b0406021c08a40578122022c1e98b650ad620e427b882d2816097c040402f8eca1bcc017404d85d606441dd81290a463ef4088816912120332008c03901621f940088cc9010a13e42ed86030a8200ec45c8b3d115a0eec89681131815005e011804d00d60d8c02980170055014e3f280b0809b0d840118b81034e1fcc54e404b87ee07d2024c36306c2058c3f28c548047013c1b082fb034e1f94006c0230019011e06c80dc807703140fa4039815a034a01bc06d01a205ec93c811b00fd008e0658aa6801b003404880bb03dd003601b81a7025e00e45948023154e1d347f3800d007500de0d380ef03d9008e0e78b85094e2a9a006c0cb001631a42c08023025e00dc01c800c8047002c4bb80a90dc21dd45e680230586436a01dcc110fb2456463c4037806e129c5704031811e01040418031076600ea018c08f0082020c01d808f008202440b3936d1bde002c200838900624d34144403b80760302022c02500bd010e74a9272807b01c409189ba80671f943ec8af6806329bc04d928a8027004c8c280310f2e1e3409c401f8192326c09e8bb2803305ac019904701c24112004c0090e361c5400f40098012006201cc06105ee047404c4037841e06dc0e78b230e662ca2018c031006e439c07090e8806f045c07990ea806b29b40e78a7c806703cc08b904880633dc47b780f11ee900b606580448053032c02080448047032c00580050256017a00fc00b0e42437a00cc0cb0016436438e910080131c5c065800b0e1e435a002c07d00a6026c01a80090046002c0658101005200c47b2800500323cd400f8033005a131411880c71ef63d84420868b00ae1fea018c00b0e321c442358f668053025404d80cb0016051404e8f2f1e563cd4796865f04da11542358f331e72224446e8867059e0fb408c40238196008c0148145006200cc01b807300b900de244934c80671c4c38c8f848063032c0058f2f1eca3d9c388809c8053032c005823d042a1d34026814f003e1c640218f48803f3dc40938f4e801311ac00f8008804704bc0548682803f11540464009812a026c00580090046014c00f8145013a40047ed874d017a00ca00fc00b019600a40b8846b003d00a6065800b008d008e0048053006a026c011821501361d3406a80390096115480640238046069c04e811d27be02a40d58336804705c400580cb02021c6438980b3000a0064845803904621314024804b20bd002600580cb020200f401a80950136008c004802902e200c438c8005003200e4262804b210500c60a793df013900a6018814f017a00a2018c00b0196040438c8005003200e4262804b201100a60d3873700d9002604a809b0016002401481a7029e0c0405e93df00663f6a014c0290016032c0808031098a00dc025815d101a45a404b80479ff211ac0a94037a0ce05c47fb40238e62002c097803700ca04c40858191008202a405786650eea053c011800900520224423924d02ba011c02590371bee218a044c65d23620224363816e8047032c38c8713000a0bf401c8047004640fc1189048807300a40638843007103567f8817120b10236065808c816705c40bb9078809b3d5402681731e79023607c8073841a1a0a01ac09b019600d4046812e80a7026c0a2812e806b01f4065803d025a00d410a807d00e602cc1b6872d06724fe406a403580fa0254065800b094e035c08080b300a600d404181570ada0302096c07d012a00fc35580b282471a3491740338246039a000c5cd00660e14000412782e63cd2091c0170233076c06841158406199c12740d383422e6a028c0d300a100d601a805081eb03d402840b5816a0142087c1bf00a1041e138805081fb0b5402840fb826a014206cc0d900a103e6093805081ef) (ReplayFast.packedGroup 3 0x29cc1f282b71555005e002801a802700140d24011800a063a005c005034500260348910800b007c00980cb0126028400580230022059c8ac80b902020014916846b269a018a002c00b0196004408180130126028453780170026032c04980a1003e009401180c3000a059c2b4800b002204040818031003211ac004401981ce23bc00c40258026032c0744023803e032c00b800b00220404081803101b1001600f8013001601dc04980cb008202a408381210dc2001200fc09301b5006600f8036802f004c03e803e8027002c09580cb0089004603e80e5004a164c04f80db0eed00061a78011002e4674000903106c6)) (q (ReplayFast.packedGroup 2 0x29ac54c8ab300b206341d5800f04ae362c4298fad23060032003cf95000700140058ac5000a005c0058003157600744599159151e001c05280b701fe002407180c31ac2028a004c0050016000c55d88b3153a04ac00a802b0032297c2f080cf085a29cc0048a80803300140058003157622cc54e8e6101fa) (q (ReplayFast.packedGroup 1 0x14001800701de013c01587e5000a04ac05f86e1150a016400083691f69001e002800301de013c1ef812b002a00ac0038021150a1b8405f91590026) (ReplayFast.packedGroup 0 0x4404980050002000c0098af700aa02f4076807901ed000600180071e06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33689 : (runProg 6 (evenMask 217) (s33689,get4 s33689 0) p33689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h34 h60 h64 h80 h84 h98 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7235,(R u1 Z3 1)⟩,⟨(R u84 Z923 84),(R Z4539 u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5502,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2394 45),Z6266,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,(R Z7442 u80 80),(R u1 Z195 1)⟩,⟨Z1134,(R Z4802 u8 8),Z1134,Z1134⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z6452,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3880,Z7803,(R Z404 u80 80)⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R Z5803 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z6662,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z584 12),Z4231,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u93 Z1486 93),Z5242,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6074,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6851,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3388,(R Z7298 u80 80),(R (R u65 Z34 65) u97 97)⟩,⟨(R u84 Z1016 84),Z4619,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5533,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2453,(R Z6314 u80 80),Z2453,Z2453⟩⟩,⟨⟨Z277,Z3674,(R Z7486 u80 80),Z277⟩,⟨Z1165,(R Z4831 u8 8),Z1165,Z1165⟩,⟨(R u98 Z1962 98),Z5700,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2626,Z6488,Z2626,Z2626⟩⟩,⟨⟨Z491,(R Z4010 u8 8),Z491,Z491⟩,⟨Z1360,Z5118,Z1360,Z1360⟩,⟨(R u98 Z2173 98),(R Z5859 u120 120),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u64 Z2860 64),Z6715,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z694,Z4334,Z694,Z694⟩,⟨(R u29 Z1502 29),(R Z5273 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z6114,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6932 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3488,Z7350,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z1032 84),Z4702,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z298,Z3733,Z7541,Z298⟩,⟨Z1203,(R (R Z4855 u8 8) u120 120),Z1203,Z1203⟩,⟨(R u103 Z2019 103),Z5733,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2745,Z6578,Z2745,Z2745⟩⟩,⟨⟨(R u12 Z522 12),Z4131,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1400,Z5147,Z1400,Z1400⟩,⟨Z2212,Z5978,Z2212,Z2212⟩,⟨Z2989,Z6770,Z2989,Z2989⟩⟩,⟨⟨Z748,Z4418,Z748,Z748⟩,⟨(R u93 Z1535 93),Z5418,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2321 109),Z6160,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3216 64),Z7050,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R Z7419 u80 80),(R u65 Z125 65)⟩,⟨Z1091,(R Z4758 u8 8),Z1091,Z1091⟩,⟨Z1853,(R Z5621 u120 120),Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6414,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3800,Z7679,(R u103 Z345 103)⟩,⟨Z1241,(R Z4887 u8 8),Z1241,Z1241⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5770 u120 120),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2784 u120 120),Z6616,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u12 Z567 12),Z4182,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5181,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨Z3038,Z6810,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z796 12),Z4471,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u93 Z1590 93),Z5462,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z6218,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3273 64),(R Z7195 u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z7257,(R u1 Z8 1)⟩,⟨Z953,Z4555,Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5510,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6274,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R Z7459 u80 80),(R u65 Z232 65)⟩,⟨Z1143,(R (R Z4809 u8 8) u120 120),Z1143,Z1143⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6464,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3978 u8 8),Z7825,(R u65 Z440 65)⟩,⟨Z1343,Z5088,Z1343,Z1343⟩,⟨Z2136,(R Z5813 u120 120),Z2136,Z2136⟩,⟨Z2847,Z6676,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z591 12),Z4246,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u93 Z1490 93),Z5249,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2270,Z6082,Z2270,Z2270⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6859,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,(R Z7302 u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1020 84),(R Z4659 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1788 u39 39),Z5540,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2472,(R Z6321 u80 80),Z2472,Z2472⟩⟩,⟨⟨Z285,Z3691,Z7503,Z285⟩,⟨Z1177,(R Z4837 u8 8),Z1177,Z1177⟩,⟨(R u98 Z1968 98),Z5708,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2651 u20 20),Z6508,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z504,(R Z4027 u8 8),Z504,Z504⟩,⟨Z1374,Z5125,Z1374,Z1374⟩,⟨(R u98 Z2177 98),(R Z5871 u120 120),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u113 Z2928 113),Z6725,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4351,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1507 29),Z5293,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),Z6128,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6944 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z7371,(R u1 Z91 1)⟩,⟨(R u84 Z1036 84),(R Z4714 u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1835,Z5598,Z1835,Z1835⟩,⟨(R u113 Z2512 113),Z6366,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3741,Z7558,(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1223 u20 20),(R Z4861 u8 8),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2024 103),(R Z5739 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2754,Z6586,Z2754,Z2754⟩⟩,⟨⟨Z551,Z4142,Z551,Z551⟩,⟨Z1408,Z5155,Z1408,Z1408⟩,⟨Z2218,Z5986,Z2218,Z2218⟩,⟨(R Z2993 u124 124),(R Z6781 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4434,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5434,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2325 109),Z6178,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3259 u128 128),Z7083,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,(R Z7426 u80 80),(R u65 Z129 65)⟩,⟨Z1102,(R (R Z4764 u8 8) u120 120),Z1102,Z1102⟩,⟨(R u98 Z1857 98),Z5636,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z382,Z3821,Z7699,Z382⟩,⟨(R u29 Z1255 29),(R Z4892 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2060 103),Z5777,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2796,Z6630,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z572 12),Z4194,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u84 Z1444 84),(R Z5188 u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨Z3045,Z6824,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4495,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5468,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),(R Z6234 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7200 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7266,(R u65 Z21 65)⟩,⟨(R Z960 u20 20),Z4583,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1752 98),Z5519,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u109 Z2420 109),Z6288,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z255,Z3620,(R Z7468 u80 80),Z255⟩,⟨Z1147,(R Z4816 u8 8),Z1147,Z1147⟩,⟨(R Z1946 u34 34),Z5671,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2604 113),Z6472,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,(R Z3990 u8 8),Z455,Z455⟩,⟨Z1349,Z5093,Z1349,Z1349⟩,⟨(R Z2160 u34 34),(R Z5843 u120 120),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2852,Z6682,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4313,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5259,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6090,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3067 60),Z6871,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,Z7323,(R u65 Z63 65)⟩,⟨(R u84 Z1024 84),Z4671,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1798 103),(R Z5555 u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6328 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z289,Z3712,Z7507,Z289⟩,⟨Z1193,(R (R Z4845 u8 8) u120 120),Z1193,Z1193⟩,⟨(R u103 Z2006 103),(R Z5713 u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2705,Z6520,Z2705,Z2705⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4035 u8 8) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1383,Z5137,Z1383,Z1383⟩,⟨(R u98 Z2182 98),Z5954,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2946,Z6753,Z2946,Z2946⟩⟩,⟨⟨Z722,Z4363,Z722,Z722⟩,⟨(R u93 Z1527 93),Z5298,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),Z6140,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z6956,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,Z7390,(R u1 Z101 1)⟩,⟨(R u84 Z1040 84),Z4730,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1839 u34 34),Z5603,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3760,Z7586,(R u103 Z330 103)⟩,⟨(R u84 Z1228 84),(R Z4866 u8 8),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2028 103),Z5745,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2768,Z6594,Z2768,Z2768⟩⟩,⟨⟨Z558,Z4151,Z558,Z558⟩,⟨Z1414,Z5163,Z1414,Z1414⟩,⟨Z2223,Z5996,Z2223,Z2223⟩,⟨Z2997,(R Z6786 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z780,Z4447,Z780,Z780⟩,⟨(R u29 Z1566 29),Z5443,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),Z6192,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7182,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3569,(R Z7430 u80 80),(R u12 Z150 12)⟩,⟨Z1112,(R Z4770 u8 8),Z1112,Z1112⟩,⟨Z1861,Z5645,Z1861,Z1861⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6430,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z391,Z3861,Z7769,Z391⟩,⟨(R u93 Z1292 93),(R Z4897 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z5782,Z2067,Z2067⟩,⟨(R Z2812 u39 39),Z6638,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u12 Z576 12),Z4206,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u29 Z1469 29),(R Z5218 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2246 12),(R Z6042 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3049 u124 124),Z6831,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z900,Z4515,Z900,Z900⟩,⟨(R u64 Z1624 64),(R Z5477 u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2362 109),Z6244,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7212,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z7284,(R u65 Z26 65)⟩,⟨(R u84 Z971 84),Z4603,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5528 u120 120),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u109 Z2424 109),(R Z6302 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3651,(R Z7477 u80 80),(R Z269 u8 8)⟩,⟨Z1154,(R Z4824 u8 8),Z1154,Z1154⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨(R u113 Z2614 113),Z6482,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4002 u8 8),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1356,Z5101,Z1356,Z1356⟩,⟨Z2165,(R Z5849 u120 120),Z2165,Z2165⟩,⟨Z2856,Z6694,Z2856,Z2856⟩⟩,⟨⟨Z671,Z4319,Z671,Z671⟩,⟨(R u93 Z1498 93),(R Z5264 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2297 45),Z6102,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6902 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,Z7336,(R u65 Z67 65)⟩,⟨(R u84 Z1028 84),Z4687,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1815 u97 97),Z5580,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2495 49),(R Z6341 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z294,Z3718,Z7514,Z294⟩,⟨Z1198,(R Z4850 u8 8),Z1198,Z1198⟩,⟨(R u103 Z2010 103),Z5720,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2719 113),Z6572,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4047 u8 8),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1392,Z5142,Z1392,Z1392⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨Z2965,Z6758,Z2965,Z2965⟩⟩,⟨⟨Z733,Z4379,Z733,Z733⟩,⟨(R u93 Z1531 93),Z5305,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2317 109),Z6150,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),Z7010,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3533,(R Z7408 u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4754 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1848 98),(R Z5613 u120 120),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2524 49),Z6394,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3793,Z7662,(R u103 Z335 103)⟩,⟨(R u84 Z1233 84),(R Z4874 u8 8),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2042,Z5752,Z2042,Z2042⟩,⟨Z2780,Z6606,Z2780,Z2780⟩⟩,⟨⟨(R Z562 u76 76),Z4170,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1420 60),(R Z5174 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2231,Z6006,Z2231,Z2231⟩,⟨(R u60 Z3006 60),Z6794,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z787,(R Z4455 u120 120),Z787,Z787⟩,⟨(R u93 Z1580 93),Z5453,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z6210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7189 u80 80),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3575,(R Z7436 u80 80),(R u84 Z177 84)⟩,⟨Z1119,(R Z4779 u8 8),Z1119,Z1119⟩,⟨Z1869,Z5652,Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z6440,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3875,Z7784,(R Z400 u80 80)⟩,⟨Z1316,Z5062,Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z5796,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z6654,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z580 12),Z4215,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1477 29),(R Z5231 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2251 12),Z6058,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3054 60),Z6836,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4531,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1643,Z5493,Z1643,Z1643⟩,⟨Z2382,Z6252,Z2382,Z2382⟩,⟨Z3317,Z7230,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,Z7241,(R u1 Z4 1)⟩,⟨(R u84 Z924 84),Z4546,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5504 u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2395 45),Z6268,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,(R Z7453 u80 80),(R u65 Z221 65)⟩,⟨Z1137,(R Z4803 u8 8),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5659 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2587 49),Z6458,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3881,Z7805,(R Z405 u80 80)⟩,⟨Z1328,(R Z5069 u120 120),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R Z5807 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,Z6666,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z585 12),Z4234,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1487 93),(R Z5243 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6076,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3060 60),Z6856,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z35,Z3432,(R Z7299 u80 80),Z35⟩,⟨(R u84 Z1017 84),Z4651,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R u64 Z2455 64),(R Z6315 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z281,Z3675,Z7489,Z281⟩,⟨Z1167,(R Z4833 u8 8),Z1167,Z1167⟩,⟨(R u98 Z1963 98),Z5701,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2628,Z6498,Z2628,Z2628⟩⟩,⟨⟨Z492,(R Z4011 u8 8),Z492,Z492⟩,⟨Z1368,Z5120,Z1368,Z1368⟩,⟨Z2174,(R Z5864 u120 120),Z2174,Z2174⟩,⟨Z2893,(R Z6716 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z695,Z4343,Z695,Z695⟩,⟨(R u29 Z1503 29),Z5275,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),Z6118,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6934 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7351,Z88⟩,⟨(R u84 Z1033 84),Z4703,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1826,(R Z5594 u120 120),Z1826,Z1826⟩,⟨(R u113 Z2508 113),Z6354,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z299,Z3735,Z7542,Z299⟩,⟨Z1205,(R Z4857 u8 8),Z1205,Z1205⟩,⟨(R u103 Z2021 103),(R Z5734 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2748,Z6580,Z2748,Z2748⟩⟩,⟨⟨Z524,Z4134,Z524,Z524⟩,⟨Z1402,Z5150,Z1402,Z1402⟩,⟨Z2213,Z5980,Z2213,Z2213⟩,⟨Z2990,Z6774,Z2990,Z2990⟩⟩,⟨⟨Z767,Z4422,Z767,Z767⟩,⟨(R u93 Z1536 93),Z5420,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2322 109),Z6162,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z7065,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R Z7421 u80 80),(R u65 Z126 65)⟩,⟨Z1095,(R Z4759 u8 8),Z1095,Z1095⟩,⟨Z1854,Z5623,Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z6416,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3801,Z7680,(R u103 Z346 103)⟩,⟨(R u84 Z1244 84),(R Z4888 u8 8),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2056 u8 8),Z5772,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2785,Z6618,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z568 12),Z4183,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5183 u120 120),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2239,Z6018,Z2239,Z2239⟩,⟨Z3042,Z6818,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4487,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5464,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2339 45),Z6220,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3274 64),(R Z7196 u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z7259,(R u1 Z18 1)⟩,⟨(R Z957 u20 20),Z4567,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5512,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z6278,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R Z7462 u80 80),(R u65 Z233 65)⟩,⟨Z1144,(R Z4811 u8 8),Z1144,Z1144⟩,⟨Z1928,Z5667,Z1928,Z1928⟩,⟨(R u49 Z2591 49),Z6466,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3979 u8 8),Z7835,(R u65 Z441 65)⟩,⟨Z1345,Z5089,Z1345,Z1345⟩,⟨(R Z2157 u34 34),Z5816,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u64 Z2849 64),Z6678,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z618,Z4247,Z618,Z618⟩,⟨(R u93 Z1491 93),Z5253,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2273,Z6083,Z2273,Z2273⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6863,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R Z7305 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z1021 84),Z4666,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1789,Z5541,Z1789,Z1789⟩,⟨(R Z2483 u80 80),(R Z6322 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z286,Z3707,Z7504,Z286⟩,⟨Z1180,(R Z4838 u8 8),Z1180,Z1180⟩,⟨(R u98 Z1969 98),Z5710,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u84 Z2664 84),Z6512,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4030 u8 8),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1380,Z5126,Z1380,Z1380⟩,⟨Z2178,Z5907,Z2178,Z2178⟩,⟨(R u113 Z2933 113),(R Z6749 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4354 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5294 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2307 45),Z6134,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6947,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7372,(R u1 Z92 1)⟩,⟨(R u84 Z1037 84),(R Z4715 u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1836,Z5599,Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z6368,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3756,Z7559,(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4862 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2025 103),Z5741,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2756,Z6588,Z2756,Z2756⟩⟩,⟨⟨Z555,Z4143,Z555,Z555⟩,⟨Z1409,Z5156,Z1409,Z1409⟩,⟨Z2219,Z5988,Z2219,Z2219⟩,⟨(R Z2994 u124 124),(R Z6782 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4442,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5439 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2326 109),Z6184,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u128 128),Z7087,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R Z7427 u80 80),(R u65 Z130 65)⟩,⟨Z1107,(R Z4766 u8 8),Z1107,Z1107⟩,⟨(R u98 Z1858 98),Z5638,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z383,Z3830,Z7706,Z383⟩,⟨(R u93 Z1281 93),(R Z4893 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),Z5778,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2805,Z6632,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z573 12),Z4198,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u84 Z1450 84),(R Z5189 u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2243,Z6030,Z2243,Z2243⟩,⟨(R Z3046 u124 124),Z6825,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4499 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5469 u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2359 109),(R Z6235 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3278 64),Z7203,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7268,(R u65 Z22 65)⟩,⟨(R u84 Z967 84),Z4587,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u98 Z1753 98),Z5521,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u109 Z2421 109),(R Z6294 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z256,Z3642,(R Z7470 u80 80),Z256⟩,⟨Z1148,(R Z4820 u8 8),Z1148,Z1148⟩,⟨Z1948,(R Z5676 u120 120),Z1948,Z1948⟩,⟨(R u113 Z2605 113),Z6474,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,(R Z3991 u8 8),Z459,Z459⟩,⟨Z1353,Z5097,Z1353,Z1353⟩,⟨(R Z2161 u34 34),Z5845,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2853,Z6683,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5261,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6092,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u60 Z3068 60),Z6875,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,Z7324,(R u65 Z64 65)⟩,⟨(R u84 Z1025 84),Z4675,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1800,(R Z5568 u120 120),Z1800,Z1800⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6330 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z290,Z3713,Z7508,Z290⟩,⟨Z1195,(R Z4847 u8 8),Z1195,Z1195⟩,⟨(R u103 Z2007 103),Z5715,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2708 113),Z6524,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z510,(R Z4042 u8 8),Z510,Z510⟩,⟨Z1384,Z5138,Z1384,Z1384⟩,⟨Z2185,Z5958,Z2185,Z2185⟩,⟨(R u60 Z2958 60),Z6755,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z724,Z4366,Z724,Z724⟩,⟨(R u93 Z1528 93),(R Z5299 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),Z6142,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3202,Z6979,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3527,(R Z7399 u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z1041 84),Z4731,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u98 Z1845 98),(R Z5604 u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6382,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z331,Z3763,Z7616,Z331⟩,⟨Z1229,(R Z4867 u8 8),Z1229,Z1229⟩,⟨(R u103 Z2029 103),Z5746,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2769,Z6596,Z2769,Z2769⟩⟩,⟨⟨(R Z559 u76 76),Z4155,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1416 12),Z5164,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨(R Z2998 u124 124),(R Z6788 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z781,Z4450,Z781,Z781⟩,⟨(R u29 Z1567 29),Z5449,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),Z6198,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3266 64),Z7183,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3570,(R Z7431 u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨Z1113,(R Z4773 u8 8),Z1113,Z1113⟩,⟨Z1862,Z5646,Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6434,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z392,Z3866,Z7770,Z392⟩,⟨(R u93 Z1293 93),(R (R Z4899 u8 8) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2071,(R Z5784 u120 120),Z2071,Z2071⟩,⟨(R u103 Z2827 103),Z6640,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z577 12),Z4207,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u29 Z1472 29),Z5221,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2248 60),Z6046,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3050 u124 124),Z6832,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z901,Z4519,Z901,Z901⟩,⟨(R u64 Z1626 64),Z5488,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2363 109),Z6246,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7224,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,Z7285,(R u65 Z28 65)⟩,⟨(R u84 Z972 84),(R Z4607 u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5530,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2435,(R Z6307 u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z270 u8 8),Z3656,(R Z7480 u80 80),(R Z270 u8 8)⟩,⟨Z1155,(R Z4825 u8 8),Z1155,Z1155⟩,⟨(R u98 Z1956 98),(R Z5694 u120 120),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2615 113),Z6484,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4003 u8 8),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1357,(R Z5111 u120 120),Z1357,Z1357⟩,⟨Z2166,(R Z5853 u120 120),Z2166,Z2166⟩,⟨(R u64 Z2857 64),Z6696,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z682,Z4322,Z682,Z682⟩,⟨(R u93 Z1499 93),Z5266,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2298 45),Z6106,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3072 60),Z6912,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3463,Z7340,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z1029 84),Z4691,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,(R Z5582 u120 120),Z1818,Z1818⟩,⟨(R u49 Z2497 49),(R Z6342 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z295,Z3719,Z7531,Z295⟩,⟨Z1199,(R Z4852 u8 8),Z1199,Z1199⟩,⟨(R u103 Z2013 103),(R Z5721 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2720 113),Z6573,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4122,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨Z2209,Z5968,Z2209,Z2209⟩,⟨Z2978,Z6759,Z2978,Z2978⟩⟩,⟨⟨Z745,Z4382,Z745,Z745⟩,⟨(R u93 Z1532 93),Z5306,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2318 109),Z6154,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3208 u128 128),Z7028,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3534,(R Z7409 u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R Z4755 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,Z5615,Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z6402,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3794,Z7668,(R u103 Z336 103)⟩,⟨Z1235,(R Z4875 u8 8),Z1235,Z1235⟩,⟨Z2044,(R Z5757 u120 120),Z2044,Z2044⟩,⟨(R Z2781 u120 120),Z6608,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z563 u76 76),Z4171,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5176,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2235,Z6008,Z2235,Z2235⟩,⟨(R u60 Z3009 60),Z6798,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z789 12),Z4462,(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u93 Z1581 93),Z5454,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),Z6212,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7190 u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3578,(R Z7437 u80 80),(R u84 Z179 84)⟩,⟨Z1125,(R (R Z4780 u8 8) u120 120),Z1125,Z1125⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨(R u49 Z2577 49),Z6442,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3876,Z7789,(R Z401 u80 80)⟩,⟨Z1321,Z5063,Z1321,Z1321⟩,⟨(R u45 Z2089 45),(R Z5798 u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2833 103),Z6656,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z581 12),Z4218,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1483 29),Z5236,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6066,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3055 60),Z6848,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4534,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1653 u80 80),Z5494,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2383 45),Z6258,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7232,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,Z7243,(R u1 Z6 1)⟩,⟨Z934,Z4547,Z934,Z934⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5505 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2398 45),Z6270,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R Z7454 u80 80),(R u65 Z226 65)⟩,⟨Z1140,(R Z4804 u8 8),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5661,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2588 49),Z6460,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,Z7810,(R u1 Z408 1)⟩,⟨Z1330,Z5071,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5810,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2845 64),Z6668,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z588 12),Z4235,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u93 Z1488 93),Z5245,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6078,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3061 60),Z6857,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3433,(R Z7300 u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),Z4654,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1786 u39 39),Z5537,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2457,(R Z6316 u80 80),Z2457,Z2457⟩⟩,⟨⟨Z282,Z3679,Z7493,Z282⟩,⟨Z1169,(R (R Z4834 u8 8) u120 120),Z1169,Z1169⟩,⟨Z1966,(R Z5703 u120 120),Z1966,Z1966⟩,⟨(R u60 Z2633 60),Z6500,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z502,(R Z4015 u8 8),Z502,Z502⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2175,(R Z5865 u120 120),Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z6722,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,Z4347,Z696,Z696⟩,⟨(R u29 Z1505 29),Z5276,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2304 45),Z6120,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6939 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z7362,(R u1 Z89 1)⟩,⟨(R u84 Z1034 84),Z4706,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1827,Z5596,Z1827,Z1827⟩,⟨(R u113 Z2510 113),Z6356,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3737,Z7543,Z300⟩,⟨Z1210,(R Z4858 u8 8),Z1210,Z1210⟩,⟨(R u103 Z2022 103),Z5736,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2749,Z6582,Z2749,Z2749⟩⟩,⟨⟨Z531,Z4138,Z531,Z531⟩,⟨Z1406,Z5152,Z1406,Z1406⟩,⟨Z2215,Z5982,Z2215,Z2215⟩,⟨Z2991,Z6776,Z2991,Z2991⟩⟩,⟨⟨(R Z771 u80 80),Z4427,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z6164,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3255,(R Z7070 u80 80),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R Z7423 u80 80),(R u65 Z127 65)⟩,⟨Z1096,(R Z4761 u8 8),Z1096,Z1096⟩,⟨(R u98 Z1855 98),Z5633,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z3811,Z7685,Z347⟩,⟨(R Z1251 u120 120),(R Z4889 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2057 103),Z5773,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2786 u120 120),Z6620,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z570 12),Z4186,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1440,Z5185,Z1440,Z1440⟩,⟨Z2240,Z6020,Z2240,Z2240⟩,⟨Z3043,Z6821,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4491,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5466,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6224,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7197 u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7262,(R u65 Z19 65)⟩,⟨(R Z958 u20 20),Z4571,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u98 Z1749 98),Z5516,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u109 Z2412 109),Z6280,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z244,Z3615,(R Z7464 u80 80),Z244⟩,⟨Z1145,(R Z4812 u8 8),Z1145,Z1145⟩,⟨Z1940,(R Z5668 u120 120),Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z6468,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3982 u8 8),Z7844,(R u65 Z446 65)⟩,⟨Z1347,Z5091,Z1347,Z1347⟩,⟨(R Z2158 u34 34),Z5838,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2850,Z6680,Z2850,Z2850⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4250,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5254 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2279,Z6086,Z2279,Z2279⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6866,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,Z7308,(R u1 Z43 1)⟩,⟨(R u84 Z1022 84),Z4667,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1791 u39 39),(R Z5547 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6323 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z287,Z3708,Z7505,Z287⟩,⟨Z1184,(R Z4839 u8 8),Z1184,Z1184⟩,⟨Z1974,Z5711,Z1974,Z1974⟩,⟨(R (R Z2675 u120 120) u124 124),Z6514,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4031 u8 8),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1381,Z5127,Z1381,Z1381⟩,⟨(R u98 Z2179 98),Z5935,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u113 Z2934 113),Z6750,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4355 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1509 29),Z5296,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2308 45),Z6136,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3158,Z6951,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,Z7381,(R u1 Z99 1)⟩,⟨(R u84 Z1038 84),(R Z4718 u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1837,Z5601,Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z6372,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3758,Z7575,(R (R Z325 u8 8) u39 39)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4863 u8 8),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2026 103),Z5742,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2757,Z6590,Z2757,Z2757⟩⟩,⟨⟨Z556,Z4147,Z556,Z556⟩,⟨Z1412,Z5158,Z1412,Z1412⟩,⟨Z2220,Z5993,Z2220,Z2220⟩,⟨(R Z2995 u124 124),(R Z6784 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z776,Z4443,Z776,Z776⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),Z6186,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3261 u128 128),Z7138,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3564,(R Z7428 u80 80),Z139⟩,⟨Z1108,(R Z4767 u8 8),Z1108,Z1108⟩,⟨(R u98 Z1859 98),(R Z5639 u120 120),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6426,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z385,Z3854,Z7716,Z385⟩,⟨(R u93 Z1286 93),(R (R Z4894 u8 8) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2063 103),(R Z5779 u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2810 u39 39),Z6634,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z574 12),Z4202,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5192,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2244,Z6034,Z2244,Z2244⟩,⟨(R Z3047 u124 124),Z6826,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4506,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6238,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3279 64),Z7207,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z7275,(R u65 Z24 65)⟩,⟨(R u84 Z968 84),Z4595,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u98 Z1755 98),Z5522,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6298 u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z267,Z3645,(R Z7471 u80 80),Z267⟩,⟨Z1149,(R Z4821 u8 8),Z1149,Z1149⟩,⟨(R Z1949 u34 34),(R Z5689 u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2612 113),Z6478,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z460 12),(R Z3994 u8 8),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1354,(R Z5098 u120 120),Z1354,Z1354⟩,⟨(R Z2162 u34 34),Z5846,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u64 Z2854 64),Z6684,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4315,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5262,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6094,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6876,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3458,Z7329,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z1026 84),(R Z4679 u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z1808 103),(R Z5577 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2490 49),(R Z6334 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z291,Z3715,Z7509,Z291⟩,⟨Z1196,(R Z4848 u8 8),Z1196,Z1196⟩,⟨(R u103 Z2008 103),Z5716,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2713 113),Z6528,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4043 u8 8),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1385,Z5139,Z1385,Z1385⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u60 Z2959 60),Z6756,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z729,Z4370,Z729,Z729⟩,⟨(R u93 Z1529 93),Z5302,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2315 109),Z6146,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),Z6987,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,(R Z7403 u80 80),(R u1 Z103 1)⟩,⟨Z1042,(R Z4751 u8 8),Z1042,Z1042⟩,⟨(R u98 Z1846 98),Z5606,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2522,Z6386,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z333 103),Z3765,Z7625,(R u103 Z333 103)⟩,⟨Z1230,(R Z4871 u8 8),Z1230,Z1230⟩,⟨Z2030,(R Z5748 u120 120),Z2030,Z2030⟩,⟨Z2777,Z6602,Z2777,Z2777⟩⟩,⟨⟨(R Z560 u76 76),Z4163,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 Z1417 60),Z5172,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2225,Z6001,Z2225,Z2225⟩,⟨Z2999,(R Z6790 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z783 12),Z4451,(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R u29 Z1568 29),(R Z5450 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3267 64),Z7185,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3572,(R Z7432 u80 80),(R u84 Z173 84)⟩,⟨Z1114,(R Z4774 u8 8),Z1114,Z1114⟩,⟨Z1863,(R Z5648 u120 120),Z1863,Z1863⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6436,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z395,Z3868,Z7771,Z395⟩,⟨Z1304,(R (R Z4900 u8 8) u120 120),Z1304,Z1304⟩,⟨Z2074,(R Z5785 u120 120),Z2074,Z2074⟩,⟨Z2828,Z6644,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z578 12),Z4211,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u29 Z1473 29),Z5224,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2249 12),Z6050,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3051,Z6833,Z3051,Z3051⟩⟩,⟨⟨(R Z904 u20 20),Z4527,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1627,Z5489,Z1627,Z1627⟩,⟨(R u109 Z2364 109),Z6247,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7227,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3382,(R Z7295 u80 80),(R u65 Z29 65)⟩,⟨Z979,Z4615,Z979,Z979⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5531,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u64 Z2451 64),(R Z6308 u80 80),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z275,Z3671,(R Z7481 u80 80),Z275⟩,⟨Z1158,(R Z4827 u8 8),Z1158,Z1158⟩,⟨(R u98 Z1957 98),Z5697,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2616 113),Z6485,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4006 u8 8),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1358,Z5116,Z1358,Z1358⟩,⟨(R u98 Z2170 98),Z5856,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u64 Z2858 64),Z6704,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z692,Z4330,Z692,Z692⟩,⟨Z1500,Z5267,Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z6108,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3076 60),Z6914,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7341,(R u65 Z69 65)⟩,⟨(R u84 Z1030 84),(R Z4694 u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1823,(R Z5583 u120 120),Z1823,Z1823⟩,⟨(R u49 Z2505 49),(R Z6343 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z296,Z3722,Z7539,Z296⟩,⟨Z1200,(R Z4853 u8 8),Z1200,Z1200⟩,⟨(R u103 Z2015 103),Z5723,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2731,Z6574,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z518 12),Z4123,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1395,(R Z5144 u120 120),Z1395,Z1395⟩,⟨Z2210,(R Z5970 u80 80),Z2210,Z2210⟩,⟨Z2979,Z6761,Z2979,Z2979⟩⟩,⟨⟨Z746,Z4403,Z746,Z746⟩,⟨(R u93 Z1533 93),(R Z5308 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),Z6156,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z7029,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R Z7411 u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R Z4756 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5616,Z1851,Z1851⟩,⟨(R u49 Z2527 49),Z6404,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3795,Z7671,(R u103 Z341 103)⟩,⟨(R u84 Z1238 84),(R Z4884 u8 8),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5759,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2782 u120 120),Z6610,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z564,(R Z4174 u120 120),Z564,Z564⟩,⟨(R u12 Z1425 12),Z5177,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2236,Z6010,Z2236,Z2236⟩,⟨Z3018,Z6803,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z790 12),Z4463,(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u93 Z1582 93),Z5458,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),Z6214,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7191 u80 80),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3579,(R Z7439 u80 80),(R u84 Z186 84)⟩,⟨Z1131,(R Z4783 u8 8),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5656,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2578 49),Z6444,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z402,Z3878,Z7797,Z402⟩,⟨Z1322,Z5064,Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z5800,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2835 u120 120),Z6658,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z582 12),Z4219,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u93 Z1484 93),Z5237,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2255 12),Z6068,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3056 60),Z6849,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u84 Z920 84),Z4535,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u128 128),(R Z5495 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2385 45),Z6260,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,Z7233,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,Z7245,(R u1 Z7 1)⟩,⟨Z936,Z4551,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),Z6272,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,(R Z7455 u80 80),(R u65 Z227 65)⟩,⟨Z1142,(R Z4808 u8 8),Z1142,Z1142⟩,⟨(R u109 Z1917 109),Z5662,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z6462,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,Z7820,(R u65 Z434 65)⟩,⟨Z1333,Z5072,Z1333,Z1333⟩,⟨(R Z2133 u97 97),(R Z5812 u120 120),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2846,Z6674,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z590 12),(R Z4239 u120 120),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u93 Z1489 93),Z5247,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,Z6080,Z2269,Z2269⟩,⟨(R u60 Z3062 60),Z6858,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7301 u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),Z4655,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1787 u39 39),(R Z5538 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2466,(R Z6318 u80 80),Z2466,Z2466⟩⟩,⟨⟨Z284,Z3689,Z7501,Z284⟩,⟨Z1172,(R Z4836 u8 8),Z1172,Z1172⟩,⟨(R u98 Z1967 98),(R Z5704 u120 120),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u60 Z2645 60),Z6504,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z503,(R Z4023 u8 8),Z503,Z503⟩,⟨Z1370,(R Z5123 u120 120),Z1370,Z1370⟩,⟨(R u98 Z2176 98),Z5868,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u113 Z2927 113),Z6723,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z715,Z4350,Z715,Z715⟩,⟨(R u29 Z1506 29),(R Z5281 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2305 45),Z6122,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6943 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,Z7364,(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),Z4707,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1828,Z5597,Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3738,Z7544,(R Z321 u8 8)⟩,⟨Z1216,(R Z4859 u8 8),Z1216,Z1216⟩,⟨(R u103 Z2023 103),Z5738,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2750,Z6584,Z2750,Z2750⟩⟩,⟨⟨Z550,Z4139,Z550,Z550⟩,⟨Z1407,(R Z5153 u120 120),Z1407,Z1407⟩,⟨Z2217,Z5984,Z2217,Z2217⟩,⟨Z2992,(R Z6779 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z772 u80 80),Z4430,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5432,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2324 109),(R Z6175 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3258 u128 128),(R Z7080 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,(R Z7425 u80 80),(R u65 Z128 65)⟩,⟨Z1101,(R Z4763 u8 8),Z1101,Z1101⟩,⟨(R u98 Z1856 98),(R Z5634 u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6420,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z380,Z3813,Z7697,Z380⟩,⟨Z1254,(R (R Z4890 u8 8) u120 120),Z1254,Z1254⟩,⟨(R u103 Z2058 103),(R Z5775 u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2787,Z6624,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z571 12),Z4187,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u84 Z1441 84),Z5186,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨Z3044,Z6823,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4494,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5467,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6228,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7199 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7263,(R u65 Z20 65)⟩,⟨(R Z959 u20 20),(R Z4575 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 Z1751 98),(R Z5517 u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6284,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z247,Z3616,(R Z7466 u80 80),Z247⟩,⟨Z1146,(R Z4815 u8 8),Z1146,Z1146⟩,⟨(R Z1945 u34 34),Z5670,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2603 113),Z6470,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3983 u8 8),Z7846,(R u65 Z447 65)⟩,⟨Z1348,Z5092,Z1348,Z1348⟩,⟨Z2159,(R Z5839 u120 120),Z2159,Z2159⟩,⟨(R u64 Z2851 64),Z6681,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4251,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5258,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2290 u76 76),Z6088,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z3066 60),Z6869,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z7312,(R u65 Z62 65)⟩,⟨(R u84 Z1023 84),Z4670,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1796 103),Z5549,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6324 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z288,Z3710,Z7506,Z288⟩,⟨Z1190,(R Z4844 u8 8),Z1190,Z1190⟩,⟨(R u103 Z2004 103),Z5712,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2682 49),Z6516,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4034 u8 8) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1382,(R Z5134 u120 120),Z1382,Z1382⟩,⟨(R u98 Z2180 98),Z5939,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2942,Z6752,Z2942,Z2942⟩⟩,⟨⟨(R Z721 u80 80),Z4362,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1510 29),Z5297,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2312 45),Z6138,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3169 64),Z6954,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z7389,(R u1 Z100 1)⟩,⟨(R u84 Z1039 84),(R Z4719 u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1838,Z5602,Z1838,Z1838⟩,⟨(R u113 Z2517 113),Z6374,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3759,Z7581,Z328⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4864 u8 8) u120 120),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2027 103),(R Z5743 u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2760,Z6592,Z2760,Z2760⟩⟩,⟨⟨Z557,Z4150,Z557,Z557⟩,⟨Z1413,(R Z5161 u120 120),Z1413,Z1413⟩,⟨Z2222,Z5994,Z2222,Z2222⟩,⟨(R Z2996 u124 124),(R Z6785 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z778 12),Z4446,(R u12 Z778 12),(R u12 Z778 12)⟩,⟨(R u29 Z1565 29),Z5442,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,Z6188,Z2329,Z2329⟩,⟨Z3263,Z7165,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R Z7429 u80 80),Z141⟩,⟨Z1111,(R Z4769 u8 8),Z1111,Z1111⟩,⟨(R u98 Z1860 98),(R Z5643 u120 120),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z386,Z3860,Z7725,Z386⟩,⟨(R u93 Z1287 93),(R Z4896 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2065 103),Z5781,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2811 u39 39),Z6636,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u12 Z575 12),Z4203,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1468 29),Z5217,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2245 60),Z6038,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3048 u124 124),Z6830,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z883,Z4510,Z883,Z883⟩,⟨Z1623,Z5474,Z1623,Z1623⟩,⟨(R u109 Z2361 109),Z6242,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3280 64),Z7210,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z7280,(R u65 Z25 65)⟩,⟨(R u84 Z970 84),Z4599,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u98 Z1756 98),Z5526,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6300 u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3649,(R Z7472 u80 80),(R Z268 u8 8)⟩,⟨Z1151,(R (R Z4822 u8 8) u120 120),Z1151,Z1151⟩,⟨(R u98 Z1951 98),Z5692,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2613 113),Z6480,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z465,(R Z3998 u8 8),Z465,Z465⟩,⟨Z1355,Z5100,Z1355,Z1355⟩,⟨(R u98 Z2164 98),(R Z5848 u120 120),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u64 Z2855 64),Z6692,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6096,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6901,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,Z7334,(R u65 Z66 65)⟩,⟨(R u84 Z1027 84),Z4686,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1809 103),Z5579,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2491 49),(R Z6340 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z293,Z3716,Z7510,Z293⟩,⟨Z1197,(R Z4849 u8 8),Z1197,Z1197⟩,⟨(R u103 Z2009 103),Z5719,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2714 113),Z6570,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,(R Z4046 u8 8),Z512,Z512⟩,⟨Z1389,Z5141,Z1389,Z1389⟩,⟨Z2197,Z5964,Z2197,Z2197⟩,⟨(R u60 Z2962 60),Z6757,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z731,Z4374,Z731,Z731⟩,⟨(R u93 Z1530 93),(R Z5303 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2316 109),Z6148,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),Z7001,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R Z7406 u80 80),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R Z4753 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1847 98),Z5610,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2523 49),Z6390,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z334,Z3774,Z7661,Z334⟩,⟨(R u84 Z1232 84),(R (R Z4872 u8 8) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2041,(R Z5749 u120 120),Z2041,Z2041⟩,⟨Z2778,Z6604,Z2778,Z2778⟩⟩,⟨⟨(R Z561 u76 76),Z4167,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1419 12),Z5173,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2229,Z6002,Z2229,Z2229⟩,⟨(R u60 Z3005 60),(R Z6791 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u12 Z784 12),(R Z4454 u120 120),(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u29 Z1569 29),Z5452,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),Z6202,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3268 64),(R Z7188 u80 80),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨Z174,Z3574,(R Z7435 u80 80),Z174⟩,⟨Z1117,(R Z4778 u8 8),Z1117,Z1117⟩,⟨Z1864,(R Z5649 u120 120),Z1864,Z1864⟩,⟨Z2575,Z6438,Z2575,Z2575⟩⟩,⟨⟨Z398,Z3873,Z7776,Z398⟩,⟨Z1307,(R Z4903 u8 8),Z1307,Z1307⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨(R u103 Z2830 103),Z6648,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z579 12),Z4214,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1476 29),Z5229,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2250 60),Z6054,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6834,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z905 u20 20),Z4529,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1637,(R Z5490 u120 120),Z1637,Z1637⟩,⟨(R u109 Z2365 109),Z6248,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3284 64),Z7229,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R Z7296 u80 80),(R u65 Z31 65)⟩,⟨Z988,Z4618,Z988,Z988⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5532,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u64 Z2452 64),(R Z6313 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z276,Z3672,(R Z7484 u80 80),Z276⟩,⟨Z1160,(R Z4828 u8 8),Z1160,Z1160⟩,⟨(R u98 Z1961 98),(R Z5698 u120 120),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2617 113),Z6486,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,(R Z4007 u8 8),Z478,Z478⟩,⟨Z1359,Z5117,Z1359,Z1359⟩,⟨(R u98 Z2171 98),(R Z5858 u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2859,Z6714,Z2859,Z2859⟩⟩,⟨⟨Z693,Z4331,Z693,Z693⟩,⟨(R u29 Z1501 29),Z5272,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2300 45),(R Z6110 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6924,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3467,Z7345,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z1031 84),(R Z4695 u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1824,Z5587,Z1824,Z1824⟩,⟨(R u113 Z2506 113),(R Z6344 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z297,Z3724,Z7540,Z297⟩,⟨Z1201,(R Z4854 u8 8),Z1201,Z1201⟩,⟨(R u103 Z2016 103),Z5732,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,Z6576,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z519 12),Z4130,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1396,Z5146,Z1396,Z1396⟩,⟨Z2211,Z5974,Z2211,Z2211⟩,⟨Z2982,Z6766,Z2982,Z2982⟩⟩,⟨⟨Z747,Z4414,Z747,Z747⟩,⟨(R u93 Z1534 93),(R Z5309 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2320 109),Z6158,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z7038 u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R Z7414 u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R Z4757 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5618,Z1852,Z1852⟩,⟨(R u49 Z2529 49),Z6408,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3799,Z7673,(R u103 Z344 103)⟩,⟨(R u84 Z1239 84),(R (R Z4885 u8 8) u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5760,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2783 u120 120),Z6614,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4175 u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u60 Z1426 60),(R Z5179 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2237,Z6014,Z2237,Z2237⟩,⟨Z3037,Z6809,Z3037,Z3037⟩⟩,⟨⟨Z793,Z4466,Z793,Z793⟩,⟨(R u93 Z1583 93),Z5459,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),Z6216,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3272 64),(R Z7194 u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3589,(R Z7441 u80 80),(R Z189 u76 76)⟩,⟨Z1133,(R Z4799 u8 8),Z1133,Z1133⟩,⟨(R u109 Z1905 109),Z5657,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z6450,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3879,Z7798,(R Z403 u80 80)⟩,⟨Z1323,Z5067,Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z5801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6660,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z583 12),Z4227,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u93 Z1485 93),Z5240,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2256 60),Z6070,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6850,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4538 u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5499 u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2386 45),Z6262,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,Z7234,Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33689 ok33689)
