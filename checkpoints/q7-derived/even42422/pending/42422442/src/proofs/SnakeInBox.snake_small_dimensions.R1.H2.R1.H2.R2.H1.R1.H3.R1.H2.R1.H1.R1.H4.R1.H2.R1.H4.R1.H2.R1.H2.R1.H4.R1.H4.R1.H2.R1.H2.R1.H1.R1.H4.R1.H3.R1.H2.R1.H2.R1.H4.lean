import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s28012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158389948460) (lf 57349) (lf 57349)) (node (lf 1288063580368977934) (lf 137998641790996) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575599) (lf 90169885884436) (lf 12953575599) (lf 12953575599)) (lf 17248919761)) (node (node (lf 9740061023700435124228) (lf 1008898685708599320) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728186064937) (lf 90170355744804) (lf 57728186064937) (lf 57728186064937)) (node (lf 1053954476615417994) (lf 135253218738246) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 140204310388927)) (node (node (lf 87420906365067) (lf 123159530799148) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458745999) (lf 1130537659237564472) (lf 131404458745999) (lf 131404458745999)) (node (lf 1777753) (lf 9076689904751377694788) (lf 1777753) (lf 1777753)) (lf 3506479)) (node (node (lf 7822230218758660702340) (lf 698139315498287116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 8781289765007005958152) (lf 4362543157) (lf 4362543157)) (lf 7315693637) (lf 3195253))) (node (node (node (lf 1597587) (lf 15034056867) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 10403102742) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 738672805482364950) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852564533)) (node (node (lf 92919001391241) (lf 123156846313516) (lf 92919001391241) (lf 92919001391241)) (node (lf 3020251147) (lf 1130511269750145062) (lf 3020251147) (lf 3020251147)) (node (lf 183623811121166) (lf 9445480653445977653284) (lf 183623811121166) (lf 183623811121166)) (lf 3162371)) (node (node (lf 44531361898509) (lf 123158993993780) (lf 44531361898509) (lf 44531361898509)) (node (lf 11215908654132681343016) (lf 1130538759554515012) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1777817) (lf 3473723)) (node (node (lf 118208171532423) (lf 1130512367516958732) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526441) (lf 9445480638052814864392) (lf 12953526441) (lf 12953526441)) (lf 7047274535) (lf 3506559))) (node (node (node (lf 13221568645) (lf 6198817656675055681552) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 1130533258909286422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758931077) (lf 11006246948) (lf 13758931077) (lf 13758931077)) (lf 17114783959)) (node (node (lf 24740152582149) (lf 1008911880250982430) (lf 24740152582149) (lf 24740152582149)) (node (lf 59926403915789) (lf 1130538757541249062) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 882796790993518630) (lf 16309182611) (lf 16309182611)) (lf 3293449)) (node (node (lf 79724123619464) (lf 1130480481410842632) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593222676) (lf 1071971070926241872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 17114587295) (lf 3211591)) (node (node (lf 48932092846089) (lf 698140415144149006) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 114358605185036) (lf 1564827) (lf 1564827)) (lf 1621353597059760168) (lf 123158389784600))) (node (node (node (lf 4765048839) (lf 7895990169053459496976) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174565) (lf 16845946950) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564335815) (lf 13959299120) (lf 14564335815) (lf 14564335815)) (lf 140753999134904)) (node (node (lf 112711552835717) (lf 1008911880922071080) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060967) (lf 138004682096688) (lf 61026184060967) (lf 61026184060967)) (node (lf 1540295949653041222) (lf 1153030364848504880) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 3195173)) (node (node (lf 99516071190675) (lf 1130512367248523272) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 138005084799080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1925351) (lf 3514795)) (node (node (lf 972878684850667656) (lf 1130522263255973902) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559197) (lf 107761669537806) (lf 12953559197) (lf 12953559197)) (lf 15906480301) (lf 878296496611885096)))) (node (node (node (node (lf 1138821) (lf 123156979802158) (lf 1138821) (lf 1138821)) (node (lf 999903581552459926) (lf 891797948303196180) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 118757188632596) (lf 17114325167) (lf 17114325167)) (lf 17181819088)) (node (node (lf 84122371432583) (lf 7084360455804573614104) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347826477860678582280) (lf 1130512369127571492) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912724033677) (lf 135254426697816) (lf 114912724033677) (lf 114912724033677)) (lf 9445881521099197104318)) (node (node (lf 96217938927759) (lf 954862088726413358) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 936856485035114564) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 123709622509781) (lf 3309873)) (node (node (lf 2080579607) (lf 10403020812) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 675614714117668872) (lf 4362543129) (lf 4362543129)) (lf 6778560549) (lf 3187075))) (node (node (node (lf 1409359877) (lf 15034122307) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 85222217875478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 828744798566744086) (lf 565315) (lf 565315)) (lf 134706483601589)) (node (node (lf 6198790635083801870468) (lf 15034056860) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 1130517866820010022) (lf 15772000427) (lf 15772000427)) (node (lf 1712333) (lf 972867685371478052) (lf 1712333) (lf 1712333)) (lf 3285391)) (node (node (lf 26939175837705) (lf 116561924325440) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170899) (lf 1130522267014070342) (lf 12148170899) (lf 12148170899)) (lf 1826971) (lf 3408193)) (node (node (lf 963853893275631750) (lf 85221547245580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499763) (lf 1062924286098276360) (lf 499763) (lf 499763)) (lf 7986798631) (lf 734173610343907344))) (node (node (node (lf 11074183301) (lf 6346436645261274316816) (lf 11074183301) (lf 11074183301)) (node (lf 2751782919) (lf 1130538756467507222) (lf 2751782919) (lf 2751782919)) (node (lf 125908377247941) (lf 11006705700) (lf 125908377247941) (lf 125908377247941)) (lf 1144050111280365782)) (node (node (lf 95117487743115) (lf 1144037461258649630) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 138001863180336) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 9445561719338782097446) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 114358941221000) (lf 1130485978969063432) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702322573477) (lf 118757658525784) (lf 134702322573477) (lf 134702322573477)) (lf 140752589668560) (lf 3457359)) (node (node (lf 10330573028832560971784) (lf 738675560569667598) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1400987) (lf 828739301008605196) (lf 1400987) (lf 1400987)) (lf 16040960235) (lf 13691805852))) (node (node (node (lf 13355786375) (lf 1008911879311458320) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 16846094424) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027366537) (lf 15972810800) (lf 14027366537) (lf 14027366537)) (lf 2089211)) (node (node (lf 7527046280383705464964) (lf 963886879764824104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 138005219033136) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 1071975465952673840) (lf 119311441649815) (lf 119311441649815)) (lf 3162407)) (node (node (lf 86321931657349) (lf 137997836943368) (lf 86321931657349) (lf 86321931657349)) (node (lf 7986421799) (lf 1130534364192292972) (lf 7986421799) (lf 7986421799)) (lf 1990891) (lf 3342691)) (node (node (lf 1269907) (lf 1130533258372415502) (lf 1269907) (lf 1269907)) (node (lf 864795044384964764) (lf 135249460641806) (lf 864795044384964764) (lf 864795044384964764)) (lf 8523735143) (lf 963862685005709347)))) (node (node (node (node (lf 1138823) (lf 123157382455348) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 1130522263658627092) (lf 319523) (lf 319523)) (node (lf 70922862534705) (lf 972858889278455828) (lf 70922862534705) (lf 70922862534705)) (lf 16577896691)) (node (node (lf 10268778631) (lf 963886878691082264) (lf 10268778631) (lf 10268778631)) (node (lf 101716168319113) (lf 1062939682415673380) (lf 101716168319113) (lf 101716168319113)) (node (lf 936861435992506508) (lf 135255768875116) (lf 936861435992506508) (lf 936861435992506508)) (lf 211114890608704)) (node (node (lf 711647915559436422) (lf 116561924177966) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189365777) (lf 138001863475268) (lf 26941189365777) (lf 26941189365777)) (lf 1777879) (lf 3359031)) (node (node (lf 5838659603) (lf 1130494775330652172) (lf 5838659603) (lf 5838659603)) (node (lf 31339638497305) (lf 101164197019656) (lf 31339638497305) (lf 31339638497305)) (lf 16443547845) (lf 3416479))) (node (node (node (lf 2483134469) (lf 123159665205334) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 1130511268676403222) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 82470351798294) (lf 1663171) (lf 1663171)) (lf 1103514964915290292)) (node (node (lf 11476770955) (lf 1008898686111252510) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 137999850209318) (lf 1417261) (lf 1417261)) (node (lf 1843409) (lf 8781478931584518651940) (lf 1843409) (lf 1843409)) (lf 3350935)) (node (node (lf 10035244958226898321416) (lf 1144037463540351040) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1482805) (lf 1130533262130511942) (lf 1482805) (lf 1482805)) (lf 2056395) (lf 3522881)) (node (node (lf 13745439023113) (lf 1071941932861472780) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371881738282) (lf 9445561702846107680776) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 16040911015) (lf 112163273441296))) (node (node (node (lf 1006706695) (lf 1008898685171728400) (lf 1006706695) (lf 1006706695)) (node (lf 127004935774343) (lf 16845684774) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736550504384708614) (lf 11140464678) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17249001689)) (node (node (lf 86321394720901) (lf 1008900885805629480) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 138002668585008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 972894631594852500) (lf 936849882931986480) (lf 972894631594852500) (lf 972894631594852500)) (lf 3424537)) (node (node (lf 12013723795) (lf 747682759421771784) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1130534362850115672) (lf 101716973625493) (lf 101716973625493)) (lf 942183) (lf 3424599)) (node (node (lf 101715094462601) (lf 137998239137806) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 7305793435686459179020) (lf 4362575925) (lf 4362575925)) (lf 16040943787) (lf 15033983132))) (node (node (node (lf 11208417415) (lf 1144037460319125520) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 16846258284) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882010476680) (lf 107764488110136) (lf 972891882010476680) (lf 972891882010476680)) (lf 1056885)) (node (node (lf 1171471) (lf 1144037461929738280) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 1130512370469748792) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976533143) (lf 130849266532400) (lf 122609976533143) (lf 122609976533143)) (lf 3457321)) (node (node (lf 117108257235077) (lf 1130534357481406472) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228177943) (lf 1130538762373087342) (lf 4228177943) (lf 4228177943)) (lf 1990819) (lf 3260777)) (node (node (lf 103364630364308) (lf 1107970730014720014) (lf 103364630364308) (lf 103364630364308)) (node (lf 4362592287) (lf 9445480641351349747726) (lf 4362592287) (lf 4362592287)) (lf 17114718439) (lf 123156577148968)))) (node (node (node (node (lf 1204363) (lf 123158188548160) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 1071941933398343700) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601584) (lf 114359276273686) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16577880243)) (node (node (lf 9731907717) (lf 123155906789406) (lf 9731907717) (lf 9731907717)) (node (lf 101166412513416) (lf 91269867372582) (lf 101166412513416) (lf 101166412513416)) (node (lf 7449747527) (lf 6789149506826970382372) (lf 7449747527) (lf 7449747527)) (lf 17249067233)) (node (node (lf 783713206178758790) (lf 1144037462332391470) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416605737) (lf 1130534361507938372) (lf 35737416605737) (lf 35737416605737)) (lf 14564368537) (lf 3506487)) (node (node (lf 87421443301511) (lf 1130504670935449612) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 9127657480) (lf 12953526453) (lf 12953526453)) (lf 1892455) (lf 3383707))) (node (node (node (lf 4630814725) (lf 6198790635077291409424) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 1130517865746268182) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459221259480481796) (lf 1153003976569258006) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8523800663)) (node (node (lf 13624500363) (lf 1008901984646184990) (lf 13624500363) (lf 13624500363)) (node (lf 33538393350181) (lf 1130534359494672422) (lf 33538393350181) (lf 33538393350181)) (node (lf 16309199059) (lf 1071946878650482724) (lf 16309199059) (lf 16309199059)) (lf 3547567)) (node (node (lf 79724190736521) (lf 123159665344598) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 1130538759688732742) (lf 64324987297813) (lf 64324987297813)) (lf 17114603743) (lf 3227973)) (node (node (lf 48932092846103) (lf 1107970729880502284) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 81373255860236) (lf 1548443) (lf 1548443)) (lf 1108016365720617126) (lf 783715955561054232))) (node (node (node (lf 2617368583) (lf 918828891647606800) (lf 2617368583) (lf 2617368583)) (node (lf 1035920284480454790) (lf 16845832248) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1035945575395639430) (lf 140748629475366) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17248985273)) (node (node (lf 112710479126669) (lf 9371729708147047514152) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 16845176880) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 1153022668266995760) (lf 65426915254343) (lf 65426915254343)) (lf 3473695)) (node (node (lf 29138736029715) (lf 1130504670667014152) (lf 29138736029715) (lf 29138736029715)) (node (lf 6936804533563976614036) (lf 129752774836328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1925349) (lf 3211609)) (node (node (lf 828746454143238280) (lf 891797947900542990) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499765) (lf 90169483231246) (lf 499765) (lf 499765)) (lf 15906726093) (lf 123156242350110))) (node (node (node (lf 1122313) (lf 6641584554839210524696) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 16510050422) (lf 31338833158153) (lf 31338833158153)) (node (lf 118761216049288) (lf 12348883000) (lf 118761216049288) (lf 118761216049288)) (lf 14093889002893308969022)) (node (node (lf 2080514063) (lf 1008905284120641580) (lf 2080514063) (lf 2080514063)) (node (lf 131403384971407) (lf 138001058168888) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 1108016358136594480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359023)) (node (node (lf 117110136348821) (lf 1130538755527983112) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544570687510) (lf 76974940848136) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 7852597349) (lf 3244397)) (node (node (lf 1288063580368977934) (lf 738675560972320788) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1040447) (lf 972855590743572494) (lf 1040447) (lf 1040447)) (lf 1144045712696983726) (lf 112163273670700))))) (node (node (node (node (node (lf 548871) (lf 864786796906020910) (lf 548871) (lf 548871)) (node (lf 105014031999119) (lf 1130504671472320532) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 9932505108) (lf 12953575583) (lf 12953575583)) (lf 17181819116)) (node (node (lf 9740061028098481635332) (lf 9371702677753190219800) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 137999715532836) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 13959495760) (lf 112713566560397) (lf 112713566560397)) (lf 9445881521099734106334)) (node (node (lf 96216999387275) (lf 1008923975818592300) (lf 96216999387275) (lf 96216999387275)) (node (lf 855780147877691534) (lf 1130538758749208632) (lf 855780147877691534) (lf 855780147877691534)) (lf 23086178390) (lf 3178801)) (node (node (lf 7822230220957683957892) (lf 1130484879725854732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639465) (lf 81372987424776) (lf 3825639465) (lf 3825639465)) (lf 7315693605) (lf 3309941))) (node (node (node (lf 7158066364012550996100) (lf 15034056771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 738675561106538518) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922748) (lf 6789140491931134230550) (lf 140750441922748) (lf 140750441922748)) (lf 1675403390463279156)) (node (node (lf 10268844169) (lf 123156980531246) (lf 10268844169) (lf 10268844169)) (node (lf 7181017131) (lf 891803996086911014) (lf 7181017131) (lf 7181017131)) (node (lf 183625824387086) (lf 828752495148138532) (lf 183625824387086) (lf 183625824387086)) (lf 3187075)) (node (node (lf 26939175854089) (lf 123159530864692) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215841098488869093392) (lf 1153059506470518852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1827027) (lf 3506491)) (node (node (lf 711652314142883974) (lf 936833944040112140) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526425) (lf 828737101985349640) (lf 12953526425) (lf 12953526425)) (lf 7986864231) (lf 3539327))) (node (node (node (lf 10000375941) (lf 6420178585559972954128) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 1071941933532561430) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 101166076067876) (lf 15369674949) (lf 15369674949)) (lf 16577781975)) (node (node (lf 9887652990688889487364) (lf 123158993813534) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90671650296583557193433100) (lf 1153059504457252902) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8929188018558074372242) (lf 91266444820518) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3326217)) (node (node (lf 936828446616682632) (lf 698136016694919176) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740197) (lf 1130534362313244752) (lf 101716973740197) (lf 101716973740197)) (lf 141302345441489) (lf 3260743)) (node (node (lf 10330428896601853558792) (lf 1130485979371716622) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056383) (lf 9396092940) (lf 2056383) (lf 2056383)) (lf 197919140266024) (lf 92369916756008))) (node (node (node (lf 9597689991) (lf 1008901983706660880) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 13959913552) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027382921) (lf 14496235568) (lf 14027382921) (lf 14027382921)) (lf 135256306548920)) (node (node (lf 112711552966797) (lf 116561924128808) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026184060943) (lf 134150821412912) (lf 61026184060943) (lf 61026184060943)) (node (lf 1540279456911376406) (lf 1153035862406725680) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3227941)) (node (node (lf 117108257235091) (lf 1130517864806744072) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 135250333057128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1990887) (lf 3162467)) (node (node (lf 972878684850651272) (lf 85221681463310) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 114358739402766) (lf 12685058221) (lf 12685058221)) (lf 1067481769849749676) (lf 783718705078321192)))) (node (node (node (node (lf 1204357) (lf 123158389964846) (lf 1204357) (lf 1204357)) (node (lf 999903581552459918) (lf 1130512368053829652) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 9932963860) (lf 17114325151) (lf 17114325151)) (lf 17181802704)) (node (node (lf 92918464454791) (lf 1008905282778464280) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335525) (lf 972867689868099620) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323533) (lf 16375513192) (lf 130306155323533) (lf 130306155323533)) (lf 9408965512754617893054)) (node (node (lf 96217938911371) (lf 1008905284254859310) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 1130517868833275972) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14564384981) (lf 3375413)) (node (node (lf 47830836387863) (lf 738675560435449868) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825541145) (lf 90169080578056) (lf 3825541145) (lf 3825541145)) (lf 16443613413) (lf 3219847))) (node (node (node (lf 2483101701) (lf 15034122435) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 137998776008726) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 891795194289455126) (lf 581699) (lf 581699)) (lf 16443547861)) (node (node (lf 1006739467) (lf 15034122396) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 972868789379727398) (lf 11745452171) (lf 11745452171)) (node (lf 14027432081) (lf 90166933192740) (lf 14027432081) (lf 14027432081)) (lf 3293443)) (node (node (lf 44531361882121) (lf 123158994092096) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 108862053875782) (lf 16308936883) (lf 16308936883)) (lf 1728715) (lf 3440961)) (node (node (lf 963857191877664902) (lf 137998105378828) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 516147) (lf 1098953083654111240) (lf 516147) (lf 516147)) (lf 6912794663) (lf 774708755769425936))) (node (node (node (lf 13221666949) (lf 6420223621556246741008) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 11007123492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 134151425392676) (lf 117111747289221) (lf 117111747289221)) (lf 17249001717)) (node (node (lf 112709673787531) (lf 6420241649148895789096) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 108862053597232) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771093) (lf 1153012772662738982) (lf 134704738771093) (lf 134704738771093)) (lf 3457297)) (node (node (lf 1204243) (lf 10402988040) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 138003205652568) (lf 103916265447589) (lf 103916265447589)) (lf 140752589619408) (lf 3211601)) (node (node (lf 84122774184073) (lf 747682759824424974) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 891789696731316236) (lf 2056363) (lf 2056363)) (lf 15906726091) (lf 15033663523))) (node (node (node (lf 10134610055) (lf 123158993698832) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128487) (lf 1269864) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564237449) (lf 16375513136) (lf 14564237449) (lf 14564237449)) (lf 2056435)) (node (node (lf 7527046286980976582794) (lf 123159530766376) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91276186993368266130636814) (lf 140754333728816) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135804250415255) (lf 1108004263508508720) (lf 135804250415255) (lf 135804250415255)) (lf 3211559)) (node (node (lf 99516339658901) (lf 1062934733338279944) (lf 99516339658901) (lf 99516339658901)) (node (lf 7986421783) (lf 1130537662727225452) (lf 7986421783) (lf 7986421783)) (lf 1925315) (lf 3178857)) (node (node (lf 1269899) (lf 1071941932995690510) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 140747018862606) (lf 1564735) (lf 1564735)) (lf 8523735087) (lf 963877533915988008)))) (node (node (node (node (lf 1204359) (lf 123158390014004) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 85222084116500) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 10066722838) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16443662547)) (node (node (lf 11342520455) (lf 123159530635288) (lf 11342520455) (lf 11342520455)) (node (lf 101166412513444) (lf 1130533259848810532) (lf 101166412513444) (lf 101166412513444)) (node (lf 1062963875027697804) (lf 135255903092846) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2105599)) (node (node (lf 783705509597364358) (lf 123158993944622) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622121) (lf 1062957274601717828) (lf 35737416622121) (lf 35737416622121)) (lf 14564384921) (lf 3408183)) (node (node (lf 5838725143) (lf 85221546786828) (lf 5838725143) (lf 5838725143)) (node (lf 35737953443865) (lf 108860778528776) (lf 35737953443865) (lf 35737953443865)) (lf 16443547813) (lf 3473789))) (node (node (node (lf 4630618117) (lf 139653010448510) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 891797948437413910) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 1062931982679670806) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 13624254603) (lf 6641602572536254922782) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 1062940781927301158) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712273) (lf 9445561718239270469668) (lf 1712273) (lf 1712273)) (lf 3449251)) (node (node (lf 10035389090457605750796) (lf 15034122444) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412517) (lf 1071965573368102982) (lf 64324987412517) (lf 64324987412517)) (lf 1663131) (lf 3547567)) (node (node (lf 48929945346069) (lf 1130534357749841932) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 7305793433487435923464) (lf 1564861) (lf 1564861)) (lf 16577781959) (lf 123156242235408))) (node (node (node (lf 1543577607) (lf 9371702673355143708688) (lf 1543577607) (lf 1543577607)) (node (lf 783718705347707014) (lf 1269808) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15503909063) (lf 101166210285606) (lf 15503909063) (lf 15503909063)) (lf 17249001657)) (node (node (lf 95117487743109) (lf 7084333443002902364200) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 118757658394672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098997070630109332) (lf 972878680487821360) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3359007)) (node (node (lf 14161207443) (lf 1130494775062216712) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 1130537661385048152) (lf 134702591025317) (lf 134702591025317)) (lf 843843) (lf 3473751)) (node (node (lf 119309428007063) (lf 1130504671069667342) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575917) (lf 82472901722126) (lf 4362575917) (lf 4362575917)) (lf 9224444023324234301610) (lf 774708756708950046))) (node (node (node (lf 13355901063) (lf 123155772538904) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061861) (lf 15973179502) (lf 31339370061861) (lf 31339370061861)) (node (lf 114362498449544) (lf 108863999754296) (lf 114362498449544) (lf 114362498449544)) (lf 1711438234930479164)) (node (node (lf 25839664226315) (lf 7084333445201925619756) (lf 25839664226315) (lf 25839664226315)) (node (lf 91277957943850287122137102) (lf 936849887965347896) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804116066455) (lf 134148204068912) (lf 135804116066455) (lf 135804116066455)) (lf 3375405)) (node (node (lf 117110136316053) (lf 1098963530357309448) (lf 117110136316053) (lf 117110136316053)) (node (lf 7986274327) (lf 1153059509289091182) (lf 7986274327) (lf 7986274327)) (lf 8929278100447367282850) (lf 3309929)) (node (node (lf 103364630364300) (lf 1130538755930636302) (lf 103364630364300) (lf 103364630364300)) (node (lf 8523358271) (lf 828740400520232974) (lf 8523358271) (lf 8523358271)) (lf 16040911023) (lf 123158389915688)))) (node (node (node (node (lf 1335435) (lf 123158187761728) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 1130534358286712852) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705568816) (lf 130851950936086) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 9224480056519836713138)) (node (node (lf 92919001325701) (lf 116559508111400) (lf 92919001325701) (lf 92919001325701)) (node (lf 101166412497032) (lf 137999849750566) (lf 101166412497032) (lf 101166412497032)) (node (lf 5436399631) (lf 7305658340891777351716) (lf 5436399631) (lf 5436399631)) (lf 17249067201)) (node (node (lf 1187857) (lf 918839889179967540) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 1098986071620747332) (lf 26941055115281) (lf 26941055115281)) (lf 14564368537) (lf 3359035)) (node (node (lf 118208171548823) (lf 882790748511567884) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973658265) (lf 135249057988616) (lf 101716973658265) (lf 101716973658265)) (lf 7449944167) (lf 3408255))) (node (node (node (lf 9463472261) (lf 1008889889078575120) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 1130522263792844822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459221259480481796) (lf 9445561710542689075222) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17114783987)) (node (node (lf 7453250302387237781643) (lf 918833290633707550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 1098969578946330662) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1153011673151111204) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 114908697059469) (lf 139653010849918) (lf 114908697059469) (lf 114908697059469)) (node (lf 93089501971846011145191444) (lf 1153059506604736582) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15101321375) (lf 3293509)) (node (node (lf 31337759285257) (lf 1130538755796418572) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 675616913140924428) (lf 2056381) (lf 2056381)) (lf 197919140266084) (lf 864780748853870616))) (node (node (node (lf 4764852231) (lf 954857688666570768) (lf 4764852231) (lf 4764852231)) (node (lf 1035923583015338118) (lf 13154607172) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027382981) (lf 12348489776) (lf 14027382981) (lf 14027382981)) (lf 16443449529)) (node (node (lf 112711552868493) (lf 7084360464600666636328) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349415) (lf 129752774836272) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 891820483057057840) (lf 48934106488855) (lf 48934106488855)) (lf 3490079)) (node (node (lf 29138736029701) (lf 882790748243132424) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424759972) (lf 138004547862632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1990885) (lf 3277145)) (node (node (lf 972861642219094152) (lf 1130512367651176462) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499757) (lf 91268994875406) (lf 499757) (lf 499757)) (lf 15906726061) (lf 123155906060318))) (node (node (node (lf 22541129293831) (lf 7084306412609045069848) (lf 22541129293831) (lf 22541129293831)) (node (lf 57728185999397) (lf 16846340214) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 135252279214136) (lf 15772262603) (lf 15772262603)) (lf 1720445434923499582)) (node (node (lf 3154255887) (lf 1008911881190506540) (lf 3154255887) (lf 3154255887)) (node (lf 105015105872015) (lf 1130533261190987832) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076770979996205891734) (lf 7305793459875714990136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408175)) (node (node (lf 6641530511650192507012) (lf 1153059502443986952) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512781245633052694) (lf 6789032397843495747592) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 7047258181) (lf 3309933)) (node (node (lf 157232243326990) (lf 747682760227078164) (lf 157232243326990) (lf 157232243326990)) (node (lf 4228243487) (lf 78072305287182) (lf 4228243487) (lf 4228243487)) (lf 17248936173) (lf 123156845396003))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112163273687086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 882790749048438804) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 101165002326036) (lf 17114341567) (lf 17114341567)) (lf 15973843152)) (node (node (lf 9740061028098951421958) (lf 1008900884731887640) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57728185999369) (lf 882795697320525860) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 130855843250256) (lf 130305886871693) (lf 130305886871693)) (lf 9445881521099734106302)) (node (node (lf 87420906365063) (lf 1144037462198173740) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260774) (lf 891820488761327684) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 189121973370904) (lf 3211569)) (node (node (lf 7822230220957885309060) (lf 698140415009931276) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 666607514862911496) (lf 3825639449) (lf 3825639449)) (lf 7852564549) (lf 3252619))) (node (node (node (lf 1089541) (lf 15034056899) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 747682760361295894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922744) (lf 9445471638550141501462) (lf 140750441922744) (lf 140750441922744)) (lf 16443662549)) (node (node (lf 11342585993) (lf 123157383184436) (lf 11342585993) (lf 11342585993)) (node (lf 11745468587) (lf 1130512369261789222) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 882795691481890852) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 44531361898505) (lf 1008923976355463220) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132547092496) (lf 936857584546742342) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1827019) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 972862741059141644) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 972852292208689160) (lf 12416524441) (lf 12416524441)) (lf 7449927719) (lf 3277185))) (node (node (node (lf 11074117765) (lf 6641539514444890226704) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1130534358420930582) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 108862657576996) (lf 14295801989) (lf 14295801989)) (lf 140204310421719)) (node (node (lf 9887652990688889487364) (lf 123159530684446) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421238059478307651620) (lf 138001057775664) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134704470319301) (lf 1153012772662280230) (lf 134704470319301) (lf 134704470319301)) (lf 3457291)) (node (node (lf 114358941237388) (lf 1130481580922486792) (lf 114358941237388) (lf 114358941237388)) (node (lf 101716973740181) (lf 1130537660848177232) (lf 101716973740181) (lf 101716973740181)) (lf 123709958062288) (lf 3293511)) (node (node (lf 10330573028832560988180) (lf 10403037198) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 135249326424076) (lf 1466539) (lf 1466539)) (lf 197919140249640) (lf 107213659275304))) (node (node (node (lf 10134560903) (lf 1008905282241593360) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 16846028880) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564253833) (lf 852016) (lf 14564253833) (lf 14564253833)) (lf 140753998905528)) (node (node (lf 6346382602072256233604) (lf 123158993895464) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 138005084799024) (lf 25841409253391) (lf 25841409253391)) (node (lf 1540295949585793046) (lf 118754235842608) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3309861)) (node (node (lf 99516339626131) (lf 1130522262853320712) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825623079) (lf 138005219033192) (lf 3825623079) (lf 3825623079)) (lf 1892547) (lf 3195235)) (node (node (lf 1286299) (lf 137998239596558) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 118756785979406) (lf 12685058205) (lf 12685058205)) (lf 1957999) (lf 878297596123529256)))) (node (node (node (node (lf 1335429) (lf 864790095440904244) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 936833944576983060) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019871287591070) (lf 135249863294996) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 7986913395)) (node (node (lf 9731907719) (lf 1008911879848329240) (lf 9731907719) (lf 9731907719)) (node (lf 92919941079177) (lf 90170356203556) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 16509747304) (lf 130305886822541) (lf 130305886822541)) (lf 2105473)) (node (node (lf 96217938911367) (lf 9371756733043346669614) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365801) (lf 1130522266879852612) (lf 26941189365801) (lf 26941189365801)) (lf 14564384981) (lf 3391797)) (node (node (lf 5838675991) (lf 1130493675819008012) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542185) (lf 91268592222216) (lf 35737953542185) (lf 35737953542185)) (lf 15906676933) (lf 3375485))) (node (node (node (lf 4630585349) (lf 123159664312355) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 1130504671606538262) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 936831191234248726) (lf 1614019) (lf 1614019)) (lf 16443547829)) (node (node (lf 1197980591564357643) (lf 123159664885846) (lf 1197980591564357643) (lf 1197980591564357643)) (node (lf 15772016811) (lf 1130522264866586662) (lf 15772016811) (lf 15772016811)) (node (lf 15101206733) (lf 1071946878650023972) (lf 15101206733) (lf 15101206733)) (lf 3318163)) (node (node (lf 44533509398541) (lf 123159530963008) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308920467) (lf 138001997692998) (lf 16308920467) (lf 16308920467)) (lf 2056403) (lf 3473729)) (node (node (lf 963857191810515078) (lf 1062934733606715404) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516139) (lf 1152996279987863560) (lf 516139) (lf 516139)) (lf 16577847527) (lf 783715955024183312))) (node (node (node (lf 13221798021) (lf 7084306408210998558736) (lf 13221798021) (lf 13221798021)) (node (lf 96218610196615) (lf 16845668388) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172895966150788) (lf 135250937036836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577896665)) (node (node (lf 95118293049483) (lf 7084324435803647606824) (lf 95118293049483) (lf 95118293049483)) (node (lf 846771849111306380) (lf 138001997414448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470204565) (lf 882806686598234160) (lf 134704470204565) (lf 134704470204565)) (lf 3490065)) (node (node (lf 1543675923) (lf 16845438984) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 1130533263338471512) (lf 103916265447573) (lf 103916265447573)) (lf 843877) (lf 3244369)) (node (node (lf 101715094462613) (lf 1130494775464869902) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 972854491231944716) (lf 2056347) (lf 2056347)) (lf 15906726059) (lf 15033720988))) (node (node (node (lf 11208351879) (lf 123159530569744) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 2056296) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564335753) (lf 16509747248) (lf 14564335753) (lf 14564335753)) (lf 2056427)) (node (node (lf 7527046286980775231620) (lf 1008923975550156840) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957943850287122169894) (lf 882806692436803640) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118211661586583) (lf 1153040260453302320) (lf 118211661586583) (lf 118211661586583)) (lf 3309863)) (node (node (lf 117108525703317) (lf 1130533257969762312) (lf 117108525703317) (lf 117108525703317)) (node (lf 3422871575) (lf 1130537662861443182) (lf 3422871575) (lf 3422871575)) (lf 1925283) (lf 3211625)) (node (node (lf 103914386137229) (lf 1130534357884059662) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 747675606690611214) (lf 532543) (lf 532543)) (lf 17114718443) (lf 123156576927779)))) (node (node (node (node (lf 1335431) (lf 116561118781504) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 137998642249748) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241712) (lf 101165136543766) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16443662515)) (node (node (lf 84122371432581) (lf 1008923974476415000) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919873962120) (lf 1071946881670430756) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062962225558880396) (lf 135256305746036) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17249067233)) (node (node (lf 783713206245908618) (lf 123159530815534) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 26941189333009) (lf 1130533261996294212) (lf 26941189333009) (lf 26941189333009)) (lf 14564384921) (lf 3424567)) (node (node (lf 87421443301523) (lf 137998104920076) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703145) (lf 114358336749576) (lf 106115288703145) (lf 106115288703145)) (lf 15369543845) (lf 3539325))) (node (node (node (lf 2483200005) (lf 139653010145347) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 1130512368188047382) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1071939182068629526) (lf 1613893) (lf 1613893)) (lf 8523800691)) (node (node (lf 11476787339) (lf 1008900885134540830) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 1130533259983028262) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 891802893152731172) (lf 15101206673) (lf 15101206673)) (lf 3482023)) (node (node (lf 10035389090457605750792) (lf 123159665279062) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864357) (lf 1130534361642156102) (lf 64325255864357) (lf 64325255864357)) (lf 1126021966727823514) (lf 3178821)) (node (node (lf 31337759301641) (lf 1098963530625744908) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 1152996279988322312) (lf 1548467) (lf 1548467)) (lf 16577781927) (lf 123154966536208))) (node (node (node (lf 2617319431) (lf 6420241635954756255760) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583082487970) (lf 2056240) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14430036103) (lf 11140923430) (lf 14430036103) (lf 14430036103)) (lf 16577667257)) (node (node (lf 112709673787525) (lf 918829992769863720) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 138003205521456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070629994644) (lf 101162049536048) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3408159)) (node (node (lf 7748434236364146507923) (lf 137997836484616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 1130538760896692312) (lf 134702591025301) (lf 134702591025301)) (lf 106994141370981130044981282) (lf 3490135)) (node (node (lf 101715094446217) (lf 882790748645785614) (lf 101715094446217) (lf 101715094446217)) (node (lf 532541) (lf 675618012652552206) (lf 532541) (lf 532541)) (lf 1941613) (lf 783715955963707422))) (node (node (node (lf 13356032135) (lf 1008893188150378520) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 16846274670) (lf 26940786647049) (lf 26940786647049)) (node (lf 118760544960648) (lf 114361557975096) (lf 118760544960648) (lf 118760544960648)) (lf 2089087)) (node (node (lf 1140973575) (lf 918829993038299180) (lf 1140973575) (lf 1140973575)) (node (lf 91277957943849737030778894) (lf 1130517868027969592) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571270) (lf 135247849914416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391789)) (node (node (lf 99516339626117) (lf 1130537656016338952) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437260579666500304918) (lf 1153059509691744372) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 1876069) (lf 3342697)) (node (node (lf 846763051944411276) (lf 1153059502846640142) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516143) (lf 882783596853985294) (lf 516143) (lf 516143)) (lf 17114718383) (lf 783720904101576748)))) (node (node (node (node (lf 1597579) (lf 123158390112320) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 1130537656821645332) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 135249997512726) (lf 106115624304824) (lf 106115624304824)) (lf 2007157)) (node (node (lf 10268778629) (lf 123156577878056) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 1130504672680280102) (lf 1400875) (lf 1400875)) (node (lf 7449747471) (lf 747687705076613156) (lf 7449747471) (lf 7449747471)) (lf 2105569)) (node (node (lf 9346855575561) (lf 1008911881727377460) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 1130537660042870852) (lf 35737416605713) (lf 35737416605713)) (lf 1843417) (lf 3391803)) (node (node (lf 118207768879239) (lf 1130511268005314572) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622761) (lf 738665108900970504) (lf 12416622761) (lf 12416622761)) (lf 7986815079) (lf 3441023))) (node (node (node (lf 10000343173) (lf 756690508969213968) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 85222218334230) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14295867589) (lf 7305793441184017317910) (lf 14295867589) (lf 14295867589)) (lf 16577880279)) (node (node (lf 1155085) (lf 1008905283181117470) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 1130537658029604902) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 9076870031144286797860) (lf 16309215443) (lf 16309215443)) (lf 3211529)) (node (node (lf 114908697059465) (lf 1144037465016746070) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337380) (lf 114359612014672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 17114587351) (lf 3342661)) (node (node (lf 48929945329673) (lf 698139315632504846) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 9395634188) (lf 1564851) (lf 1564851)) (lf 1621353597059760168) (lf 123156242300952))) (node (node (node (lf 2617434119) (lf 1008900884195016720) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 16845930564) (lf 1384489) (lf 1384489)) (node (lf 14564253893) (lf 13153894448) (lf 14564253893) (lf 14564253893)) (lf 17248755897)) (node (node (lf 95118293049477) (lf 954862088323760168) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189349391) (lf 138004547862576) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426915254295) (lf 107759119401008) (lf 65426915254295) (lf 65426915254295)) (lf 3522847)) (node (node (lf 1243022085866012676) (lf 1130511267736879112) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002857885867424759956) (lf 130852286480488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876163) (lf 3293529)) (node (node (lf 972878684850667668) (lf 936833944174329870) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 9529851918) (lf 12953559221) (lf 12953559221)) (lf 15906676941) (lf 123158389833758))) (node (node (node (lf 22541666230281) (lf 954855490180153368) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 17181925504) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 135253084520516) (lf 13758980235) (lf 13758980235)) (lf 1720445434923434046)) (node (node (lf 3154370575) (lf 123158993928236) (lf 3154370575) (lf 3154370575)) (node (lf 131404458746023) (lf 1071957876786708536) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061472918) (lf 1071957873766760504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440943)) (node (node (lf 7822122132367603810436) (lf 698136016963354636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437512784544570589206) (lf 78074452492296) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 7047258149) (lf 3285391)) (node (node (lf 157234323775510) (lf 1130494775867523092) (lf 157234323775510) (lf 157234323775510)) (node (lf 8523341871) (lf 7305793436785970806798) (lf 8523341871) (lf 8523341871)) (lf 16040960209) (lf 123156846370860))))) (node (node (node (node (node (lf 1106053) (lf 123156980588590) (lf 1106053) (lf 1106053)) (node (lf 999886538786652302) (lf 1130511268542185492) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 114359142055956) (lf 12819226783) (lf 12819226783)) (lf 140753462198480)) (node (node (lf 9740061028098951421956) (lf 1008901984243531800) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 89462576903014139050622984) (lf 891802896575283236) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 130306155323589) (lf 135253889826896) (lf 130306155323589) (lf 130306155323589)) (lf 9445881521099733975230)) (node (node (lf 96216999387271) (lf 7084360467899201519662) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071952929991475342) (lf 1130512371275055172) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 23086178328) (lf 3244337)) (node (node (lf 1237015) (lf 1130485979237498892) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 82472499068936) (lf 4362543145) (lf 4362543145)) (lf 7852564517) (lf 3449251))) (node (node (node (lf 872488965) (lf 15034122275) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 1130494776001740822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441906360) (lf 747680004737122326) (lf 140750441906360) (lf 140750441906360)) (lf 16443662517)) (node (node (lf 11342651529) (lf 123158188490816) (lf 11342651529) (lf 11342651529)) (node (lf 11611234443) (lf 936839992360697894) (lf 11611234443) (lf 11611234443)) (node (lf 22549241872) (lf 891802890870849572) (lf 22549241872) (lf 22549241872)) (lf 3219847)) (node (node (lf 44533509398543) (lf 1144037462735044660) (lf 44533509398543) (lf 44533509398543)) (node (lf 434227) (lf 1130517868967493702) (lf 434227) (lf 434227)) (lf 2056415) (lf 3375425)) (node (node (lf 963857191877664914) (lf 1130522263121756172) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 864792845361676440) (lf 74773770403848) (lf 864792845361676440) (lf 864792845361676440)) (lf 7986798663) (lf 107212853870608))) (node (node (node (lf 13221601413) (lf 1008893187613507600) (lf 13221601413) (lf 13221601413)) (node (lf 3154452519) (lf 1130537656955863062) (lf 3154452519) (lf 3154452519)) (node (lf 15369543813) (lf 114360215797796) (lf 15369543813) (lf 15369543813)) (lf 140204310323415)) (node (node (lf 86321394720907) (lf 1008923974879068190) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307651596) (lf 107762541953072) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771141) (lf 828753597881057318) (lf 134704738771141) (lf 134704738771141)) (lf 3244301)) (node (node (lf 114358941237384) (lf 698139315229851656) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702591025331) (lf 1130538760359821392) (lf 134702591025331) (lf 134702591025331)) (lf 140752589668568) (lf 3342663)) (node (node (lf 10330573028832560988168) (lf 16845488142) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056371) (lf 140746884644876) (lf 2056371) (lf 2056371)) (lf 7449976939) (lf 94568940011564))) (node (node (node (lf 11208302727) (lf 9371756716550672252944) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061863) (lf 14496784472) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564335813) (lf 15838576688) (lf 14564335813) (lf 14564335813)) (lf 140753864687800)) (node (node (lf 7526974222789667537028) (lf 1144026466813460520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34637770711055) (lf 135250333057072) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415303) (lf 1062968266563715120) (lf 135804250415303) (lf 135804250415303)) (lf 3326245)) (node (node (lf 117108525670547) (lf 85221278810120) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825524759) (lf 140754333728872) (lf 3825524759) (lf 3825524759)) (lf 1892515) (lf 3309923)) (node (node (lf 1302683) (lf 1062934733740933134) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 9530310670) (lf 12684992669) (lf 12684992669)) (lf 8523735147) (lf 112163273637928)))) (node (node (node (node (lf 1597573) (lf 123157383241780) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 1130517865612050452) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 738671705970737172) (lf 1581121) (lf 1581121)) (lf 7986896947)) (node (node (lf 92919001325703) (lf 123158993764376) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335497) (lf 137999715991588) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062963875027697860) (lf 17180917864) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8658083905)) (node (node (lf 6420178585566483398790) (lf 1008911881324724270) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 107762542248004) (lf 35737416622125) (lf 35737416622125)) (lf 119311441764505) (lf 3424565)) (node (node (lf 2080563219) (lf 747682759690207244) (lf 2080563219) (lf 2080563219)) (node (lf 35737953542169) (lf 9127198728) (lf 35737953542169) (lf 35737953542169)) (lf 15906676901) (lf 3391869))) (node (node (node (lf 1409392645) (lf 123159664312387) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 882790749182656534) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 972859988790083606) (lf 1630403) (lf 1630403)) (lf 16443416757)) (node (node (lf 9597722763) (lf 139653010391166) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 91269867831334) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027432081) (lf 828752498369429540) (lf 14027432081) (lf 14027432081)) (lf 3326211)) (node (node (lf 44533509398537) (lf 1008923977160769600) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089970077883973778) (lf 1062958374113345606) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1728667) (lf 3506497)) (node (node (lf 1253401) (lf 1130533258238197772) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 7674674271766769500168) (lf 417835) (lf 417835)) (lf 16040911047) (lf 864780748316999696))) (node (node (node (lf 1105927) (lf 7895963147455695224848) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 11141341222) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 140748495257636) (lf 1630279) (lf 1630279)) (lf 16577896633)) (node (node (lf 112710479093899) (lf 918828893258219560) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763674276) (lf 114359611818032) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098997070630109380) (lf 891813885987192880) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195157)) (node (node (lf 10134659219) (lf 738675560167014408) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 1071975468972752984) (lf 134702859493557) (lf 134702859493557)) (lf 876647) (lf 3293521)) (node (node (lf 119307280507029) (lf 85221681004558) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150015983770) (lf 7674674273965792755724) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040943819) (lf 15033663555))) (node (node (node (lf 13355835527) (lf 1008923973939544080) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 15838961772) (lf 57728185999399) (lf 57728185999399)) (node (lf 118761216065732) (lf 17180917808) (lf 118761216065732) (lf 118761216065732)) (lf 8658002029)) (node (node (lf 7527046286980976582788) (lf 9371909852132142661672) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957880799342247591950) (lf 1130511270958104632) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 135804116164759) (lf 129749620686896) (lf 135804116164759) (lf 135804116164759)) (lf 3326247)) (node (node (lf 99516071190661) (lf 1071941932593037320) (lf 99516071190661) (lf 99516071190661)) (node (lf 7986372647) (lf 1108016360619688046) (lf 7986372647) (lf 7986372647)) (lf 1990851) (lf 3228009)) (node (node (lf 86321998758028) (lf 1098963530759962638) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592303) (lf 6789149494732342476814) (lf 4362592303) (lf 4362592303)) (lf 16040943791) (lf 123156577935400)))) (node (node (node (node (lf 1597575) (lf 963875884313002048) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 1130533258775068692) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 108861718052886) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16577880275)) (node (node (lf 92918464454789) (lf 1144037460855996440) (lf 92918464454789) (lf 92918464454789)) (node (lf 828755251310133384) (lf 1098968479434702884) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062963875027648652) (lf 747687701318516772) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17249067201)) (node (node (lf 783713206245908614) (lf 1008923975952810030) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622097) (lf 1071964473856475204) (lf 35737416622097) (lf 35737416622097)) (lf 1777877) (lf 3473719)) (node (node (lf 118207768879251) (lf 828747552983023628) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 118756383326216) (lf 106115288703129) (lf 106115288703129)) (lf 1099008066820014244) (lf 3359103))) (node (node (node (lf 4630683653) (lf 139653010710654) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 936833944711200790) (lf 125906229502117) (lf 125906229502117)) (node (lf 178127595151426) (lf 1098960780235505686) (lf 178127595151426) (lf 178127595151426)) (lf 8523800679)) (node (node (lf 13624270987) (lf 6641611579735509680158) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 1071947981182058534) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430150867) (lf 972867686445547556) (lf 14430150867) (lf 14430150867)) (lf 3514795)) (node (node (lf 10035389090457605734408) (lf 139653010784382) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864341) (lf 1130537660177088582) (lf 64325255864341) (lf 64325255864341)) (lf 15101321431) (lf 3195205)) (node (node (lf 48929945346057) (lf 1130537656284774412) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 78074720927756) (lf 1548459) (lf 1548459)) (lf 15503777959) (lf 123158389719056))) (node (node (node (lf 4764803079) (lf 7084324422609508073488) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 12349300792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503777927) (lf 135251071254566) (lf 15503777927) (lf 15503777927)) (lf 17248985305)) (node (node (lf 95118293082253) (lf 1008901985317273640) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 10402725936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 1071957873766367280) (lf 1761367) (lf 1761367)) (lf 3440927)) (node (node (lf 1220629) (lf 828747552714588168) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 1153059507812696152) (lf 134702322458773) (lf 134702322458773)) (lf 1892581) (lf 3539287)) (node (node (lf 119309428007049) (lf 1130511268139532302) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 6789077437138304417806) (lf 4094074925) (lf 4094074925)) (lf 1639370194860933164) (lf 864780749256523806))) (node (node (node (lf 7305658333200028598407) (lf 6420223625954293252120) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 16846323828) (lf 57727649128485) (lf 57727649128485)) (node (lf 118761216065672) (lf 118759604551736) (lf 118761216065672) (lf 118761216065672)) (lf 70927023792239)) (node (node (lf 25840603766799) (lf 1008901985585709100) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 1130522266074546232) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 140746079141936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457325)) (node (node (lf 117108525670533) (lf 1107970729612066824) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544570687526) (lf 1153059509825962102) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 7315726437) (lf 3195245)) (node (node (lf 1302559) (lf 1130485979774369812) (lf 1302559) (lf 1302559)) (node (lf 516127) (lf 891790796242944014) (lf 516127) (lf 516127)) (lf 140203773452463) (lf 864785697394393132)))) (node (node (node (node (lf 1335443) (lf 1144019869408149568) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1130538756333289492) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 140747555733526) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852679221)) (node (node (lf 11342520453) (lf 112161730035756) (lf 11342520453) (lf 11342520453)) (node (lf 3154485291) (lf 882796796832153638) (lf 3154485291) (lf 3154485291)) (node (lf 7449665551) (lf 8781397866791225835556) (lf 7449665551) (lf 7449665551)) (lf 2105537)) (node (node (lf 26939175854093) (lf 9371810779537410097204) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 1107993270875504708) (lf 35737416572945) (lf 35737416572945)) (lf 15101272217) (lf 3440955)) (node (node (lf 118208171532435) (lf 891797947766325260) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 747672308155727880) (lf 12416622745) (lf 12416622745)) (lf 7047274567) (lf 3473791))) (node (node (node (lf 11074084997) (lf 123155772473360) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 137998776467478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369609413) (lf 91270471270436) (lf 15369609413) (lf 15369609413)) (lf 17114783975)) (node (node (lf 24740152582155) (lf 9371756724247253647390) (lf 24740152582155) (lf 24740152582155)) (node (lf 59926672416781) (lf 1107976778201088038) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 828753594659766310) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 114908697043081) (lf 698134917183275016) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 138002668781648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14967038111) (lf 3162439)) (node (node (lf 48932092846101) (lf 1130484879860072462) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 101164465455116) (lf 1564843) (lf 1564843)) (lf 1621353597059760168) (lf 123155503407128))) (node (node (node (lf 4764917767) (lf 7084333429808762830864) (lf 4764917767) (lf 4764917767)) (node (lf 26940786663461) (lf 13288824902) (lf 26940786663461) (lf 26940786663461)) (node (lf 13356277897) (lf 13288128560) (lf 13356277897) (lf 13356277897)) (lf 140753999134936)) (node (node (lf 112710479093893) (lf 1008905283852206120) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189316623) (lf 130852286480432) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 108858631045168) (lf 65426780905495) (lf 65426780905495)) (lf 3178789)) (node (node (lf 86321931657363) (lf 891797947497889800) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 138004682096744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1876131) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 972862741193359374) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 101164599672846) (lf 12953559213) (lf 12953559213)) (lf 15906676909) (lf 774711505823563816))) (node (node (node (lf 79790579942186610048679940) (lf 7895963151853741735960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 747687708499165220) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772246155) (lf 140750642741316) (lf 15772246155) (lf 15772246155)) (lf 1720444884563640382)) (node (node (lf 81604190059559036492267526) (lf 1144026467081895980) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 1130534360702631992) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 1153022668267388984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457327)) (node (node (lf 7822230220957885309074) (lf 1130481581190922252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 639585917098639368) (lf 1515577) (lf 1515577)) (lf 7852630117) (lf 3482023)) (node (node (lf 157234323775502) (lf 85222083657748) (lf 157234323775502) (lf 157234323775502)) (node (lf 8523341855) (lf 675621311187435540) (lf 8523341855) (lf 8523341855)) (lf 17248936145) (lf 123156845584428))))))
set_option maxRecDepth 524288 in
private def p28012 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a943a04e55843216d412a4d638432358a724c42b1c91394e0398d549ca301d46aa4e4f823a0202726c0711b99392e01481bd0105392626d84509c0f08447034e478b421d82722c0b30a69390e0378d569c8315ec71fc59b0b7d38f609480809c7715e46f64e399a8637b23bac7750d85378e6f186c28f1736c403f47778f161dda71bc5850c451b263c486c89c6b0afc2c08e2a9c671ba41914e3180320462717c6990a72152238dc7990e360ec270fc4050d36108a3b0c21104d2387a381c2190ec11ba638186e89c5b0edc181434d869a0d141e74e2b8b8e175a714c0af0236044a2b3c5650ace008a713c2d90225385670a87448907120c29a4e258c7615ca711c0571c351d963c587650aa91ab610c8258810f1ab439d4085810a0004043443b885200b421d4dad839a35f239bcdad0e6d388601684fc9c3f0b7c1254e1d85b2046270dc42b0b4e13642284e198ed616fa70bc40b0a820822377c7750ddd38563af86ec9c271d14705ce0b0b7538462bb85c09c1f16b43248e0d8ad217e2705c75f0ee538266cc876a9c0f0b8412544fd8852161421d44fb89f6148c27e4e05896e13e2701c6110b2215ca3bac7250eea16f226fc5a709be1142700cded00ae1dcc04186c18ebe1b026ffc03b0272374a6fec00b000e068a6fdc21104da092c6d8808286c719040d3435f86c60ed41af4df98a6e15123b0c0750ec137de0b684d298131a3c47841ab835630140de8c76835706ec0e08c08834f06ac00981a69beb085c022823a9be7053c0bd4df1896214746f24def8032033c69246f78efe1bda6f6c59f0b8137ae14f82f09bd316541214de7815e0392105c3b9076614ec105425b880e096a6f2c69d0a95347e68f82f09bc71c943ba4225841e00c416082249bc3053c0c04ddf8d3e182a6eec3a11bb71a7c2124dd98aae15642fc86049baf02bc0894dd5815e043a6e9c0af01d137460a780af0045373e0b38d069b9b08642da825a9b9710046ac4dc9874210926e3c4bf0a7e13d26e2c3790f3a1c563c3871483e707940f94dc3874210726e0c0af01cd36fe0f581e501cd12e625c861a8f031e043a04dbd8eda1e063c587809b7702bc0884db984360a9c0114db7880210726dac42b00c211426d9c2190b6215ca6d8c1170d7536be04086e18dc236b63c586bc9b571dbc383c7850e0d36a62df8da78496369608b876a8e9f1d7c3a747038f121c0a6d1c73f0f121aea6d0c013003204426cfc5730cd6185c29a4d9d87de10526cdc3d50ce510e621484389b331e2439f4c3f9b3230fc62a825f189130fe13b826b187d36666208c6504ca31426cbc20f0449184e33586129b2b10a42bd84388c27184c29a4d938af617026c8c2a5016a043a6c7cd8f025a047c5f14d8f976e049c5e04d8d829e05f26c5c19b0a7e0832077c54108161a22075c0eb001203ba6c4c43d0921361e1fb818903f936161fd80fd03fd360e254860a8eb30fbc3ad420983ce0822353c4050d11061635986d682ff05fc0058184884f085c01f859306a60a441204425884e0ecc21246a5800a1a9c352445980e61162368c7870da1000e00180010eb1116621784f30b6611626a2c4090d1501ee02b812900f6317a441c57d044921de43b85eb110501ee03d812900aa01440278bdd18a231a417f8d5280f704a40958c61025201ec632845b1a8a3172262c4c50a6936062cd85c29aff18bc331475b87aa1062354c7890ed51416354875b0a0935f60a781a88d1719a43454d7b885a085c02680229af335d42e04783854a0b32367c78b0d9d1ab635687829aef27b44f585349aeb35c43b64d738ebe1cea6b8c78b0dc121e61c088789adf053c373c04906ae0602358c6b10dcd02ee0f580ba8eb314143ac843a9adb1df43ad4cf98b36167467c4d6b8b5e16dc1824d678432359a6b4cd41139d359e12c85b708e90bde17b83ce8943128435a86d89acb19a412d85b10b6a1a2a6b1c5b504b1358610c825a9abf053c0d14d5d87ce07c26adc17702ce008a0b8c16302e2008a6acc2a50611355e21784589aab10bc2db84589aa708642db825a9aa30f842114d4f8e721b1e3c286c69a8b166c6a24d4b83ca352a3bcc7850ef135363c587368ec316dc12c4749800600042c085d708721de43c287388d6b1ad43a446f58f221bd23a8c75509c91ace35987508eab1d543b087189a970f840f94d498e761d7c3724d4787be34823acc7370f161d62342c6690d09351600180010af610e42e08d438e6e1e2c3b64d4183ce07ac0884d3f854a0c1269ec22f059d34ee1ef841c9a1b0e5c6864d3981be07ca69bc21b043a0f3a690c2a505a51b361f68d2082671cbc09986b78d6e1b3269ac22b07c60b32699c10d041534c6394870d8f221c32697c431086614d2696c3431a570a941f183ce9a530f94693c16b1a0d34960f981ef07ca0602691c24718a1348619383788ec705cc0f141178f121ba208ac1150022045a398c7a3082a1ae635c87308d471a8c3b185549a3f346c33e4d1d85e2346e3cf86ff8efe1bfa37cc7990df134660a780229a2f079c1054d15896e134a3c7c7910f1d344e39386d38f321b4a688c7a10db71d8436d47978f321e5a687c3951a1b0f7420e4d0b8f2e1e643934d0983ca038c1f381f283e307940b681f09a0f07940f84d05814e078a20dc3ed0835340e2e983c90a69) (q (ReplayFast.packedGroup 6 0x1142362c5891d8d1a9601f823e86e309cc76342b980a2048c03f4191829e073c0218ea8815b083c21586bd0d7635c46cc8d9708a20ae4159837106da064436280ad0d4934660358d189e4f04bc0424f25829e35ea791c5ab04953c8676381291b5d3c7e12180e302fd38c60368cac835b01ac71881ac9e3b00ac0948daf1ded01ee041807b01093c6e17886ff0d893c662d08e489e2f020436087731bd93c560148e4b0e6e3652789c7730b7d3c466a68f0f805a36523d2c06d0f493c362d085c09e1716846c942e78afa00ac02886bd0d7635c408b8733044e1d846fd832707ae0b94173871b0de60b1a784c02908713c1e2c48e029e0b01140a14f03828e03aa780c615065d3bfe03886ac9dfb01242c9835704813bee2788d569df3009c7784ef78afa3b1a77ac595009a1132779cee901093bc677480809ddf167c0158eed8afa3b722e8c5d1055d3bae01680829dd31b047484ee78afa166c6bc8ec69dcb15f471f4ee38eea393e01380511c9d3b860a7835103013b7e14587029dbb1dd40404edb8d821dcc6c04e078b4a381a76cc35104813b5e2d2875e9da31694013811d1da13b560358cb69da7169402a81251da30ba4767c0811d9b36c41254ecb8b6e095a764c063027202bc65b4ec780620aec6cb4ec58b260902761cd750a993aae755876c9b570c8c6d5854c9d830f8c6904ebf832e055275ec5230a893aee13b8eb89d3f168474f4eb98b123ade6cb8d4908713ad66bc87329d6716541204e578b2a08fa3a1cc9f09b614162828742829b0534055802f1cad3ac603281d10151395e2158e57193d3abe01f823a9d5b15f46bc4eab9ae2089a754c4cb03013a9e1f28d069d3f00e42be8e8b9b7a16fa724c57d0b81380e01c8438984316846104dfb8b4209c41254d5580aa09c47254d4f996e32e600c81a8996f16ac03081171c4e092a65ac5e10c0932b617f8ca98b6235823d2c2ff0f49329e6fd8e8c994b15ec74f4c9f80be392243fc28110fd141e2838bd8855b0ab42b945079d16141a622c4cd089902c62e880b1055d141e622850700ce355264dc4030845141e5ec8e8b0a0d03162c080ab00660afc0628d4f0871141e6238507193601a464f4c0f899e0602283c5071952119465a4507994a311c65a806908be329c2808c490a0e303a653c49d1972355c13585af195932964418c47194e01a46524cb59c06329a654cca9196e170e13585c2994f329c2e18cb49d4b15dc7094ea3876e07ca750c5770b753a7e39d8e8c86ab0d542674e9d8eda16ea6fcc401084132f62d78d56994b12746ab85b30b5e32f41b48cb08a0f16842e18ca9194a364c3b88d6d0a0e06342814c219bf2369a607c5c3181e32922e1c5c31b4d303e2d08d931cbe1dac08b8da7184236b46074e9b9a9a3a663b6854c9d2f102c74ac5411a2d327e24e8d570b5e327a749c76b1bd93a463b9854c8b87045c2e14cb9893a355c2d78cb89d1f15e42e04e8d80663652745c49b188d3a266a184369d0f06342284e858af61cfa741c2df04953a061f08d069cff100c1024caf9c12153264cc32902a9220e4418caf193209ac65145c589a214ac24845c38ed615362e2854d0b8539ee29d82069cd71dac2dd4e478a820832705c47d01752a265438a890a69380e65a8c9b04d6329a6fdcd431b2537e66d28d929b7b1db46a684389b4f016416f85a1049535963a787729a67199c30886649a4b36f43114d03818e008a64ec53b1a2d220e4418cab04ce3272441c26f0502325a3d2c5b104ad1e662bd8dec8f2301c473d478980aa37ea3c3c1e51a491cfe2d0873e8f0b15dc735477f8b42369a3bec5a11c151da610c8d648ecf19b4681476180a2391a3afc0550ec11d762168e0289bf10ac26f4733841e220a111c20f044508a61078228844f083c1134437885210da366c3810d9911462158450849708441254725880e34ca36ec7330db91abe39286ae8d871c9436146ab8ebe1aaa3a6c75f0eb91d163af8744815b1dfc05646f18efe1bc2365c77f0d951c3e3c3870e8d431e4435047118f321c42391c77d0f491c863c2874c800b1e2400245558ed2155238fc7670aa90ec639183b08e3b1c7c1d846c58e420ec2350c71d076102b636280ac800b1a8400246ab8d560012357c6af000914262848df884b7086412d4de9842e37a225cc66b097108962c182249b17079c6c54d3b880234ea353c6690d4d05560f481548c3719ac30d42af84360aba341c6690d051a1e33486868d1319a434442578432095a12ac21904a91206218848083df07940f741f583ca07d2121c2170485090610b8240847b085c11e423f842e08fa129c21904a51136216844c8ba719b42e9432f843a0cba261c433098508ee10b823a840f079c103420d83ce0832102c1e7040939f60388d6281df19a40774d5380ea354a73dc219034e04241294e79832a008a73bc28f0e0539d6308864885af15ec39d8da885a30b441db82d69ce701a46ab4da9806e365239fc26b1b511aa62cf873f0d5237b2738c28f1cdf019c12cc2190b620962736c067051e358a735c2810b7d1cfe215873f08a2135c0d44e6988fa124a6d3c26b042236041708da69c1709ac2e14da984220b846d4473b9c161cea733c1a91ccb00640894e638af216ea730c53d1a89397e01b8e5d9b26396e6a18d949cb302a400481129caf) (ReplayFast.packedGroup 6 0x21435e86bf1a9a1c1c19182bf1336160421c474980a607ac0f48d7b03ce06bc4f381a30b8e261451782bf0e91279e02b8a19166606ec76f8afc8e1300943fc898b152a04a419187050e121ddc3608e35150a012c4fc807b03d2079c0d781b111eb068c511425784ae23d452548ff9bc6020247ac8f511fe09d44b3c27712cd23fe47f825714e61fe411286e30e0e0b8c0f581e70232271247fc8f50f8e095c53987f911fe24fa4d6c0551c0d23fe4c58583004a09d46cb8d710eda38fc4d448f58a661f1c020849507720f2416982570ff21ba2171c2e3023e0c8a374c1e5113d095e539853303d607a46bd84950f8e012401f83b907920b4c37488f5133624fc4c0858111fe263c12b859913520a0c7f348ff84d226b247ac1eb03ce0afc47a88ff02321f4a47fc8f50a520f0412b85b50d1617ac47f46e9809200fc0f581e91af6009412e89e7057e2a444ad8a0502522b6c54f82e10b4a015419186e904952b6e12e81eb03d235ec1458aed161e06ec2cd87851bc601ea548c5810ef738d47f8877a93cf09744d4859b1fcd26b617085a500aa092c3758d4d1e111fe63fc8fed13591fe615d82bf15211f4e3e982e305be2ada3e9c5330a5214bc4e582e11aed1f260f581e702311f1e1dc83c905a614cc0f481eb03ce1f1c56d89930f922a0416087f9092a10b401182190fa62a644f3825d16b2089456586df0b56018408b824b05b2046407e89ce93cf086454c87df04ca2b5a3fcca8105821fe23e4c53303d207940f582171af6008c24a87c892d707a40f58f128f8f279c1dc83c905a625ac0f481eb0f8e0af415f898b042e35ec011842f0aba267c11f825d1ff6268c24d897d1a823ff605284729ff70afc217899f03d607a415e898b1af6266c2998495131e0f241e08ffb060625f416f88049ff701842d58b2f127e00b4767c1eb03ce04646a082d902363b3a7facdb101011f1e1dc83c905a614cc3e384950ff13c4e11f82170aba008a589c3f1082d1fe60f481eb16261fe401147c787720f2416981e903ca07ac21687c700453a0e741827704d629fa741ca8d04be2aba597c13d1a81279e0f481eb13ce2cbc0114b5988be0a52597c3b907920b4c10b8a91135a0aec589c1e50f8d2ace052829493cf0ee41e482d312d62acc4d681eb03ce10b42178b13165e00cc2d5806116b22a4415d858904be365c4f386de96b3157411f8f1316b1279e08b8e83049638744f34f1384ba2acc2178b2f085a2c4c019857b1e263fc66b984389e2716ac789496b8a6607a40f58219004610b4217855d092a3fc44d68b13165e00cc7fa8a91047e0974146896b16b204a47fcc0570b3e3fde2bd8edc9feb0aec3fc4ff18a6610b424a8ff1057a1fe27f9c2771d693fc62ae842f085a3fc415f87f89fe3266c4cf898b0b0208fc12e828d127e26a4745c02d0b3e3a2a7f7c0610e7d3fb615e898a9fd708640f481eb1fd60974141893f007e008c2ae823e9fd707ac0f48d7b1336166c10c8fe7004610bc2ae899f047e127c14685bf12fa24fc3b9802d00ae1b040408fe9823635027f3c1eb03d235ec4cd80491cbe260215cc1eb03ce021415c811b022225f2282c4d90a0a386a7f2c35304793f8e2ec85dd0ae53f862c6858b099d3f7e1f68375082e3f7638a872a9fb719b42e785349fb3086c10c83029faf02dc0578535077607ca7eac19f0342008a7e9c4b71fa3142c2684fcf86ae3ed27e6c2ab061110c62168431091d3f1e14f80fb1f8d3f2e29f819b040d3f2629f819b04113f1e18883fd0bd6347a7e2c45308dd3f0e06f81f49f8314ac29284f89f7f143c7d44fbd8aae15842f186049f77022c0a34fb982d60d7a7d6c3d3061e3eb27dbc0a102913ed62c982429f6719043324fb188120c2e320853d0d0d0c1e18583bf060d3ebe0b681ee9f230f947c84fad853e0b1a34cc6991f5717d47d24fa982da13427d3c19d03c13e9620486889f4717ac1784f31853a3cc27d0c0d903dd3e7e34e85469a3b17ac68e867e9f3b1be41754f9b82be3e6625f81549f170ffc31c8f8a872f0e5c2104f9780da094a7cac3ff0cf93e4e29c85468e1f1c3c19e4f9182d607d27c7c58f047d0ace159833a9f1b01c46af4f8b832619fc7c4cd1104011bce38d86f305893dfe7bf82f09f0f0e642104f8580e2094a7c1c58f04793e06350871306e93dfe36d87009efb12b47174f7b81b2352a7bcc5930cc53dde05083a505353dd62ef85db0ae53dce04a81489ee30fcc33d4f398d3e3ce27b7c3e701ae07d40af8169011202846dc8f5a8193034c0644f4d8a3e3d327b6c22b06b1032606480229ed712d40a447558eaa0de27a6c69d1e993da606d81489ecf05cc2694f658e2a1b5a7b1c5b104a93d862fa8409060a01b41844f2b87ce3caa7afc4bb02a93d761318cc29eb7035c0fa82d3059a05a47ab4f59859a3d5e2c7824086b708ac1ad4f5587be3cda7a9c4b709ed3d4612383769e9f1a7c7a44f4d896a152a7a5c06d00453d261d184249e8f018c08c47178dfe1c5a7a2c5e101b60b4a7a1c0fd04013d0637f82ec9e67101c7994f3f8bd619f279ec3c5059d3cee0bc8d069e730e642124f378802108a79ac6390cf53cce0848c9c9e6309141824f2f8c6619ea796c59304793cae06b81f29e53012411d4ec7847a08ec2ab800704ad3aa636586d89b4701542d580831b46))) (q (q (ReplayFast.packedGroup 6 0x292c15d87df014a1eaa4efc2bb149520164c7898b1352097c2d5806103d6079c78c876b022e387412547e7900a2694299842d0922046452981eb03ce3a0c08880a50fcd20161e489a50a6610b42488a6314a60f0418189df100a3a0c5768aaf153e167c6534aed8b560b7c4ea89e314cf09ac6534a2f893627524efc49b12f9269653181eb03d235ec29984910232294c4c481eb03d2085c01f8023025a1ec405287e712ef293c1358a6a8fc310bc52f47df83d207ac3ef87e1004525ce4cf8499136125be24c8b16928702046d88e068f1701543c58e068233046453548ff8056009c4c548f580923f3a371c4d712a1139e028846113bd0ae608b87608233294c4a5828311ea030c0f581e711fe250c15c802709ce1b8c4b7859f00ae256c623849909362a544e48ecf02320bfc53f496f850614cc294852f15123c74773805500a22ccc5518cad13b1257e582895b15091b8e0f481eb1af611ca273c94b0186294c47a88ff057207a40f584e70dc62a2c6bd84788dc70a0c78e8ee700aa01445a78aab0d7e277a273c0c314a623d44a588ff0572250c3718a4b11fe030c529894b11ea0ae44af89430dc610bc14181e903d6085c6bd80230092139c58b8a0512de36022b4c5690bc525be013876d0ee63534360807b00fe06bc4f3896e89cf0a0c273876d1a9a3a32273ce411b2616642ce84e716dd257e4a182831dd2257a4b7c1e903d6288c6bd8e8d145d257e013807b1c9e02040d7805500a6279c51286bf13811b8e013828305763bdc78e86e30dca014402987070d820c8c03d82d9035e279c3e489c08573250c14189a512be25bc4c5802b05721b043b982830a990ae615c8081035e014c4b9496f8506257c21781e903d6085c2c78d7b0046266c0128049130225bc15c807f035e25ce4f3898492df1af43608d4d0ee613f47208d93136a26c42ce85a10b9226e44c786111b65257e0f481eb133e257c2cf80571af6266c0168ff6928704bc09489a291ff252c529894311fe04a44c448ff818617f452982830a6614a429788ff12be25bc5448ee7166525be013828300ae256c0408edb1529257e4c5899f12b7015c77748ff818617f4529828303d207ac6bd895b133626c44cf802d1c82015c47f495b83d607a46bd828312be2c5c599859f12b5257e0f581e91af60a0c2cd8a5b12b7009c6c987730d82253e040805714bd250e47a846114cd139e2738d56927f09dc77b48f594a607a40f5894311ea24fc4ad8d7b129e09dc77b8d710eda07ac0f48d7b129e09dc2a648f594a60a0c47a899b0a9a04a401382830eda1dcc6b886c11dee01ec0408a850382015c02a8aed160a3b7c54f48f594a60a0c0f481e503d635ec47a898b0afa00ac2a6876d0ee635c4360822705720cc40d781b7037a26144c08957809637ca47ac95703d607a46bd82831dd2009c0f481e700f606bc0db88f492af0a0c7618ef69287250c529495180ae11424a1c9430506251e74d8f0e9287257c2bd893f12ae00cc4a1825d04ee09ac4a7895112de36a427e89471dfa25ca4b7cd6312ee167439d4943994e16642cd859d0b4225bc4bb89511ac63584718828b05b2250c4a7811f1ae70aec6d5495f8af60a044af85c10eda1dcc6a686c11ae624fc71ac0330871257e1408e990b42167c14081e903d635346b88da90a9a1dcc3608d73127e257c4a889470d8a08644a78049085e008a6b9c02d038201ec15c4afd84ca2a0256dc42d085e11d21aac1e903ca14bc0be835502f5279e0f481e709d206924b3c57b0afa2b1c0268a80919f16742e0489f84da0704041456783d207ac2b347058e0a2b2a42cc5610bc51f1e35885548e932b2c24c8ace8e0b2b3c24d89ce892b1d2411240c394a6030c537407f80a606c403f40c387720f2416987c70186252c38285330082125415f86e88ff304b404c88588e13025c42c812d14c51c16012893f008200fc4cd87f913163aec4d446c78e66095e3728d731b29030e4c482570f8e00941dc83c905a604a4384870500ae030c06289e30f920bfc55782690b563b3a062c0570aee0a0c78b40c382520afc01280ab113e0314587804d151a09d411286e30d8e030a062c1290189227e2bb82830b3e3b8a382c025113e04a415f8b2b0506233c375870506460b643e489d91b4e32a455148cf8aee14cc0f485290a5e07ac6a68d71044a2a246bd84391609227e094853308b6125415f84b310b11c26299849302520afc03c83b907920b4c38447498dca1b0403d47098292216235fc1eb03ce0bfc08c42578d7e095c1418a6a84af1afc3e382570e1210d44b388ce8e13095c49f82bf07720f24169853303ca125444f42578f8e02640f581e707920f0412b811106111afe1e483c104ae0c2416c87c707720b4c0f581e70d7e1d24012870913ce24fc020803f13361fe44c585810646365c6b8870493cf0afc19187050eee35c471a8225119f233c0268041129d233e4ad803f15091c2629989b112de0afc0208495119e025c42c46bf84ae0b643e380250d7e1fe438485831b2e1b8c383832307920f047f483088d7f0f241e08257060a0c243e383b905a607ac0f386bf0e93046c08846bf80920b6401287490d7e279a548cdfd145d1afe0f581e91af6020435f870706460afc4cd85811fd626a24f3c2d913620afc6d58b5c8e9307ac0f48d7b0e92) (ReplayFast.packedGroup 6 0x1b0408b877301fe1d8476b8b5c81ff2abc55b8e41153d02ae03c811900ea0f0403783c90606095c0a1875d00de01cc03a804f018602ac4d48a3d13c62abc6d88a428157030c027807500e601bc05581e712d61f4c421845510c203fc4e589c113d625f40c580270f1503fe3f3849d0d760ae455b40ab93ba28dc4d18aa70fce009c05582df01fd25ae00a8a6f0b92163c00b85af0ae601bc0398075009e030c4b589cb138225f42d0802701021b043b983730b7e27c42bc861113dd25ae03a80c30fce1aec08b8da7149d1f9e72789888ebb0464037807500e600540618a6f1532273c56b899314522b3c2d080271da6393c56f86bd0d8217242d78d4d0ee63a341b98ac715ce1d747478ae28f8b2a9c16f89dc818729bc12e80c30f8a1f9c108811900ea097406187e7042204643e2806d12d60a0c4f18b2b1427127c24d8b5d0bfa2cf24b5c0c30f8a09743f38211023201b456589cf093e126c56f88918bfa2b3a3f3c7e715ae09f454047e7850609d454640c38186252a3efc39f034d084602282108acf10b454582190a6607a4294852f03d6012c3648023151201c42cf8a23036e1d0a043c0871c6d13fe0e580a88423163c165823e81870844527806701860974529811909fe1f9a108c0c314ae099c52940c384ba030c10887df013a159c3564705891636fa362c139023115160f281eb023236fc2f080e48187030c2a2806700ca2894514826b1479151606181e903ce068c51044ff859625aa1aac51d0a89030e061814d800e00ec08c40c386aa284c1aa814d04ba02a406181391122061c12e81e90a5214bc0f582191ac6008c21784ff0a0e1c1413b86c49427019c448ce8315ae2bf454c435584ba163c11f82cb06a905360a6813f06ab0464108c0670fbd0536234818704ba14a429780a908da118c027806300ce13dc1aa84d1161e2cbc2c7823f059605345098b2b11222d220a6c2110b4209ac4e7899315a62b2c0a689fe965f14bc2688529030e13dc5978b4f11222a2c1328b48969f2cac1328a86965f284c13289f8961f14bc2688529030e13dc5558aa313f6224626d81b311212bce0e88dfd1d612bb60de8e009487009c72780ab01ff03fc35d49df808e12246df49a587920ee40f281eb01ce03ac02282ce8d9307a40f5821900ea008a2a9c589007236bc6cb418f8a2e11da07fc2110d92045c12580ff0aa6063c002426384c6168477647c980de1f224cdc57704e216fa4c5cff7161126065998a43156e0dc45a749779b0a25ce6898416907b052408a47f980ea3b2a3f0c6f70e591b164f186c516791f7e4bb8a528f8b1f1454c8283155d1f16134827115ad1f0e12b88510bf614a42a447a783ce210429983c90a520f042978309109603f44e789dd1aee1f4c24c807513b11c266f187848dd30b847198e0686e306dc26d8da284af04645298989023e04a44e280631295046612b81190186294c4c4811f06e1095e08c80c308d2095c052809f14a60f240f483b903d61ba40118217059a1f843d546e9818604642348257014a07943d34371965e271212bca5304ae085c10c8e8303ca1f0a12bc11906e200945358a530dd2262452d8257127d1ba601f8a4a86e329ac52981eb03d2008c1b8826b0ace1ab4527437183ca1f12061c6e9167a1f7c06185b10d5a04643ef821915da1ba4584857b134614cc2488a53079207a41dc81eb04ba0a3c1468af3059a277c62383711ae21db43848023085e1e6459246e982321f7c10c8aed14a607a40f589890dd2097414689810ff22c3c546803305763ae23fcc5330a5214bc3fc8e8d194e1cf42cf86b1127e2a223fccb05150a167c3d8cead127d1ba60f581e90fbe0864374802314a6030c3d28989025a14cc08c8aed092205143d846e9907a294c37487df0232086457680c30f4a2624096803f0ff23a3439e86b1127e272424d8a86907b294c37487df023208645768989025a07a40f5842f004600fc3fc8e8d0e7a1ac449f8a4a8ff300fc0f28eef10791ba63ef853302320864576849101861e945298989079207a41dc81eb0ff210bc011803f059a2a3415d86e88ff3278c362c49b1655030e08c87df04322bb43fc825d051a030c4c589a91362266c01c857d1b7a3902061ca5302321f7c10c8aed0ff2097414686c5134a030c74d8e1c818714cc52981190fbe086457684910ff20ee41e4828d059a097436289a5018625cc77149a5843207a40f58981885e027c01146c593462c245a08b3d188e1b142cd857b1af11fe653181190fbe08640f481eb0ff200fc011842f13491fe652981190fbe3b0c299821915da124406183c907720b34771803d0ff226044cd4eef961e09dc54249738ff225ca4b7c96f16093b8e0f481eb004615742b585e29d870ac44b58ec313bd25ae01f896a9d873b0c3818e1c9303262c4d489b1130209dc76dc59b1cbd3b0e22789731d370aec24c8a9493bf268c15d8c46934b298c52f849914e51f9e525827314ad1f864ef89888fbf294c08c8a63134a0ee41e482cd0fce1f843ef89889c3b14cc294852f133e0aec5444db193c60b7c5574cad94fe0b7c4e44b6f94fe3a0c6d38a8c95db07a40f5842d0082008a3f3c7e714c6201624d89c48fcf1f9c1dc83c9134a0b34531811914a620143efce83025a07943ef883d813e026441e47df9d0604b40f481eb0046)) (q (ReplayFast.packedGroup 6 0x8c03787c28acf07a40f5804f00aa008c10b8a7e898f02ac1b882ff0b86034c21786c90186159c26345c394de07940f5811b025e03943d38d490fcd159e537848d01861af43608d4d0ee6365478c8a9e85ff034c21786c906e202ac06181e503d603b46df82b102360bfc39986e50d82131e0408055149d0bfe6df811b14de07ac0f280ed059610bc36480c3150229fc02a85a101021aec36081170ee61d846fd8d9305fd0dc6069842f015601e40618a6f03ca07ac012802d005600a43a486c9025e069424680ed05620b2c53f85c31b560bfe3e182d90f9106965428a050b1e0844165824306a20a62069c0ab00f229bc1b886c701a60094016802b00521e2c0d284a505fe123452d42ff83ca07ac07682cb150a27e42c6844d099211da0d2c0c314de07940f5884311fe03b41658c47150a27e42c6844d08ce13342b38a9716de369471d40d3818629bc0f281eb01a6069417f811b01ce1c1407286e105620b2c39e86b1188d0bfe0d280d3018629bc17f805701021af46a684c70dc3365442144c78186015c04086bd1ae229bc0f281eb01da0ac416587330bfa311a17fc0c314de07940f58b2509161c1409d80ed13b20ac41658051150e02043708732834b034c061812f034a1af44a741a59a9a35c40d28d9514b5069609784a500f2030c537853303ca14a429781eb0b1a123422680ed08ee131c15882cb0e662a2454b80570b3e15e476e40d394de030c003804700860114069883d01aa06946a68d95160a210c542812f12b5034e0228043000e030c15880d3034a35c43998a4a834b0bfc0f481e70d7a1d040408083024606bc52f859f08a2135c6a081a5137a06c44e042ff83d6079c02b805500a22a8c4ec82ff021d20f60228043008e030c0f281e701d6046c41e86bd0102021402b8053035e37f4519483d8186257c6a6883d1b52282241ec0c31ff11b1e0618a6f03ca07ac56580570d8e1d2404086bd0d8235346b887730f4e1f9c07689671bd91f9e2468d95158d1e9e0618a6f05620b2c3998a808e9307940f587a68d8f29bc0f281eb02361b1c012802d01ce123456346c78236030c53781e503d61b1c07380e5091a0ac41658ac71b2a2a0439e86b18d621cca363c047158e167c0618e5c86e302ac537837102361f9c5658adf0e920094363474995be1c143a446c7818629bc0f28047008a2b1c5408499159e122c07582b10d8d1f9e08d8a6f0a6614a42978123025e1f9c41e8d7716821c140038d40907b167c0618a6f03ca20f44218dbf01d60094023804505622a142be8eb4907b030c0168e5b1c811f9e0618a6f03ca2ccc592848b0e0a277c0758025008a2c141588a871c8235d439943718156030c0f481e706e2086441e87e71666166c4a18e410ee61b040408085009e014c0d781a31465250e0618a6f03d207ac582842d008e008c3c5804f1dd91f9e0618a6f03ca07ac02b80810d7a1b046b88773128625ac3cc8b170fce123439982b101d925ae2cf80c3008e364c58b4943818629bc24f84991c82256c47f8047008a257a47fc84303ca07ac3e180e701da04ec430c2cb188d210e245848d161120f610c80c314de07a40f281eb004a00b401587e70f16127c3e1806d004610b44af82cb01da122c24c8b088f1714cc0f285290a5e07ac544878b16091f9e0f281eb162e1e2c54a47c383ca07ac4ea878b13911e9e01287a68ebb04ec6a0437181560f241e0830506e22b2c56f849f0eba273a3d3c02d00562b1c540878b891a0b2c076475d83ce1d2409d811486e30dc40558a7300aa030c53781e503d6381c39f86e90dda15ec15886c101020094076848b091a25bc58443718156030c53781e503d62a8c55b895b14fe0b2c02280ed0916126455340ab8186046412b804f01561d74036806b0f161e9c1b8898f1546289455b80270b3e12640408aa70d761b046cc8773193e03fc2338aaa86e3030c08c875d00da1e2c05587a700d60dc40138993133e26143e189b11fde0d9c2bc89970c9e26d21b8c5a1023201ac02782570186020435d86c1022e1dcc6fd87e705c22b2c51483710e922b4c2338d93158d1f9e08c804f0186095c04086bd07920f04036830500d601e40f38981022a05242338f11162d1e9e08c804f04ae2b5c4d48aaf16ba009c4a1478b94de172408c875d00d601b402782570bfa1f9c41e87a705b2030c12b8119009e02ac3ae806d00d61e2c42189a9131e1f0c2cf8dfb0c22045c4da876b1d1d210e08c804f04ae030c01380810d76045c08c875d00da013c5358dfb149d20f608c80ab002a005c03c8a6f0ae6163423947e78b5a030c3e180271de22abc51e837316c51f0e4c2898f06e626e23d3c75d14de17f403c81e710791e2e5958ef9133d1d76055875d16562764061899f1c9e1b043b980c30a991d763ae8a6f0f16009c4be849f093626c42fe89a28f170464027825701863bc23afc5ab0ebd1d764f18a1314dd0ae62fe8a6e8157095c08c8079018629bc03a806f01560a5415c814305d31f0c3d342b9823201d4055806f009e030c53785fd05722abc53f8a991e3a263a15cc119009e0ae456f8b5d152a3c744d842b991fe046402782571fea1694703824b05d2273a055c11900de01d402780c314de02ac2fe845b05722b7c54c89cf1da2264a15cc0c3057227ac4f189cb1d0a275215cc7e70d76) (ReplayFast.packedGroup 6 0x8dc4bec2a5059d25be317893a92d717bc2f9857284eb09d4790496780863c7a4afc7411edd256e2d0899a929f07947eb489f80aa227a24ac0310929252e13b8f1c928700e475d48ff801237ba467c579119d22461478af290c312dc7df484f820e3eea03dc02700f5210e13b8ee6908309f44ad483d87f23cd235fc51b0d7d20e60308f22900b164c7f24037806e13f23f3c5af1df51f960e68f8c89bf09ac6d3405f80be137a3f1c1e51a711c960f387248b230f840f8437d8b1e0df208cc59102311b2621786c88fa7013472b47c9809a37a23e2c4090bee093c69f47c39a0e07cc0578d5a8f4f0ffc33d478b87a60c74209436b8da61e5c0fe836b0cf51d860bc875d8c5e134a3a4c6150ae619ac1958d2a8e83035c7c84615849e17cc69f456782d60e6c1af83590c2a0ca42b985f30acd1a9e34d86a68e0b03647d746ef8bea1b8634980ee8d8f062c0fe46c58a82102c34346bf8a461ac63178f668b870f141da822b059d159e1828309015e3d2a1adc3e3073a08ac79e835a8aa70efc1d985e105a5151620485f50d0914ce31f8e248a5f102c2a080ef0d0e17c4712450781ae0f9c115839d1a6a0a6c1e2808b012e0d640b28db8898f08ac14d44358816391a1e0c3af07da0d9420943ab87da0c3c14f841307620d961b282ea86fb0114165824286f70a2c6b143718af63a2a17fc02d1b790ba61be83ab06f50b9e015857d1c01098e02a8dfa83d715ec39d8e20829b353478341198096311207fc065029e072c0d440d38a221992061c43d08f102ae377824a80ff01fc4a580ab0186018c36240c3815605340618a6f011a0464131814d03d207ac05280d3004610bc17f40d3878208647ec87e3149e271416f8a52815729bc0a68545029a03fc0618a6f0a5214bc034806701260244031806509ee0b9c12b80d31b7e0ba424680ab0a0d0b9e1e083c90606079c42588391082213c0c58a29144a0b7c4e040ab83d6079407282b1018602ac0d2c589034903fe173846501fd0ba60f281eb05960392055c0ab1609069601c8eb681ff01fc4a58371018629bc235846d05d200ec0d280ff16562b2c5518b05027230844ec42e9818629bc08c8257011a024c03182e8834b030c53783c9078200ec07f80a50272023418181a5100a1f14567437194de0b9c033846d023200ec07f86c505ff298c4028a5e85cf01fc4a542b98eda35c41134263827e1c12113c0390b12365a0d2c1e903d61f8c3f2802281ff07940f580e50bc2039a069c11b0e0a095a055ca2f161101fe53580ab00f229bc0f281eb01a610bc113807f004a00b401580290d92210c0d280ed08b6218203fc22701a602ac537826305ce01fc15c8a6f085e1b2402385fd161101fe05580d3044e098c173842f018603fc364804700860114563807f0236048c6a089d481ff02ac069822704c60b9c06181e903d603fc6bd845b188e2d045678aa70afa131a07fca9f06e2015456389d50246020456387d301fd0b9e5378843017a030c0f281eb000e013c03a806f01da36fc29982cb0236116c5428081153e0b9c4ea4263844e034c05580c314de07940f5843505fe098c003804f00de14cc24585fd0e0a03b408d82b1059602042a98a81195a03fa299cacf0ace2a9a131c2ff044e29bc13182b98bfa2a9c02a85330186168415c8ecf0acf27740918ff50ec114ce4488a6e84c70bfc2bd8435044e034c21780ab0186098c54c8acf00aa14cc02189ff1e2a1184569453394de122c06181e903ca07ac382802301da046c10b82b10aa62a02131c3710fa6098c02880ff09cf048c04040ff8d761b0408b87731bf603fa131c9cb04c6131e02a873e86e303c46a08263023604ec2cd8aa700aa262a17fc22701a610bc05580750d92010c17f811b14a6048c1b88d4113790dc61b880750186048c76d826286e310bc3648045008601d435f8371098e2b3c09189dc898f046c0618a6f03ca122c23080eb0562131c02881231e2a2b4a263ceb913910dc64ff812313790bfe05580d3085e1b24021857b044e030c5378dbd05fe283472085fd14310bfe06180d3085e1b2405580450af636f403a822700f229bc0f282ff0d7a35346b886e106e21afc15c8c470e660ac4781437180ea0f241e083710612354a1b8c0f106e10bfe2bd8dbd00ea02040428051037a0bfc35f83719c82098a17fc05109ce2772131c5330a5214bc6bb875d1681089e06980ab01860dc417f8007008e010c0228263098e089c35f807f0af636f42a6407f83ce2a14502857d162e166c2df87730d82021403f81af1521089e0038047098e0114021842f018629bc2e18a85140a27542be805101021af43608d710ee6089c2df83390b3a166c58d8b1f0ace2c5a2e1c007098e030c6ca81e70e7a1b0c040808500a2014c0d78dfd1381159e2e486110b1636ca263c1e7023604bc0928dbb139d098e17f800704c6046c09781251ad1098e05582ff0086001c1b880d30186098c040808500aa014c0d789fb144a279c0de8aaa84c702ac17f8045008e00341b880d301861b043b984c70ace015413145678d821dcc35e8d4d085e030c5378a9f01fe17242d784fd1b262aec2ce858b157e18442b944c7950a3c2c53f42ff86e2034c21780ab018629bc0f481eb0d920bfc24685c3098e159c04086bd0d76353408b87e71b2a2a1454f82170ec2)))) (q (q (q (ReplayFast.packedGroup 6 0x3f0a344c92b081615040f38a4f114d1a065f98f97197d174e033829a898f2234460818917a6069c32085110d2619921b1c11517b90b5614b80b106ee270434985210cce18bc496429781620ddc4e0836305aa29ac1ea8a3d098e2a442e986930a42199c332863f0d02029c68281e111ea393414b4681822a2b1c12a8bed17f609bc52588d10db21b4c36d86ff0e4e0eaa2e9c11517bd131e51e866907c6131c57e86930a421994333863f0c7618b458281e502d60d142e985ed0d0234dc2b945d383ca0f8c3348b091a6e1a247ba85730a4a174a584c3e3077a0d6410b8f750c052c1612a811517b62f9c137889c95fb045451e8bde95e73d441d782ea957f12a465a423781de102c2a08abf046d29ae34985210cce18b453583e50d2603bc2f687d10f9a14ba535c69301de17c431685ed03ce29aa16ac363138202c416a8a3d022a2f7c3498beb0822290a16ac9c106c60b52573c43d1fa52b8e306808695bf345c0578a2e846f17c42f683e3081615040f38d17145e29ac057823685ab1a4c50c423787c6177c11b82d495af0fbc3ac829f1f3a1c9a55fcd17016a28ba35fc16502ea008a1b1c9c101620ddc34985450bea3e943778a8b0c1212a456988fd063a0d8c35f893286c72afc1b1864d08da11842338c5b18d631945c78c1318be31742bc8285005a06d47004ad38d262b3e2a2863f0bea1bbc20482a514e60d1c7b08dbb1a692b2e1f783f111711da63b4806d1d2926e614f89b8958f0e1c46b42ad878a0edc1e482ac957f0d8c62d8c63182606e455dc895032621d255bc10b00452abe0b0802295570cac30d4087810e00da553c7fd100215ca551c38911092a7e31788aa951719047304a138652008a1a2c3870fe502e61f18d2b1a6e0cac2b940b186ee270450980b9068a1a4c05888fb121e0c4454542af848e2fb2058c8fb121e24ac2548311053e19a42f285ed0be203ec54a88c103ce102c15785fb114e0f9405842af921e23ec14f83110bca03ec54a88c103ce17c42f6892b09520abc54cc5dd0c152a566c283fb1efd0abe334854108161b1415788a694ff0bac1b681f8868b17d449584a914fd02e64e0837714260d1405c4a4f87ca3cec47f8a2e855f0f9469b8d2f0ae60cac30b83cf055e14d21a2c34515222a545278a7e952f02f40fa4a4f868a2a442fd8a4e952b18042fe8a8b81de290a1a2c3450952296e2fa8a7e93c70f9479d87e31a0e1c9447f899b82ca008a2e6c9ff000e01046ab8476868b17d453f85f5081219a43008fa50a8a148c1a2839d081218fc32a83470b9a178c7f088aa8d6f0c7c18e88d088631adc3974347860a2a2c18440b1886202c41a342af88f611f415743479a6e0d1c1e7452997b62f641328be68927011c23c42ad9a6e0ab41e743458a520f9468381f3068a010c1e782ab01d102e64e0837713c60e7452d40b181620abc05c8492868f0d1c1a1832b133615ca548c317063a23da52dc69314b5293e1cf8a4e93c7278c4e04a8d87e22752545c06d0d5928de0f98d070086374a509ca13146e17844954a89921e238418a8bdd11c2243c7cb8a87848e0c546284a3794260dec48780fb146e04545ee831514af0e744704a3786f628da509ca5714252a166c78bbd18c204845ee4a819b22375469a4a7f8d26182252fc12b1779295e52f85d5073a0e7c34980ef13f2295c539c4091ab127e6334811508120a944fc8f611b7529be0578d3494d719a42a0840b1a2e28bc69b801d016a15cc531c32b079d297e2fa85fb073a296e1cf8a57941a293e50c8a429497235c6c288b0948704545ee8a3d81f603e445c4a3787c615042058d17145e02d405782d2946725cc6c342a7854e044a517c2091a2e28a6035811286f70f8c33484090bea0a9469f8f61059e0d0c1bd8d2b0a521a2a509c39d0d26273c5068a13144b1a4c6374a13873a1a4c4e78a0d18ce0e7434989cf141a19bc5094a239a26104a510c047089928662a0840b0d8a082468b864100d6399a509c693139e0e7415886031ec631946288c6b0aee16841a985bb187e3104111c76d1ae2088a506c31f062e235a504c063086928165c789fb18a127fe23c8e7308dd27ee033825293f30a941f1807f1a5a0b324f8c343079d279e2a0840b0d150dde4e0837713cd27be18b875893cf203c40989e70d2624842ec85dd0a66199428b892293d7148433249e78d26360c49049e38d26273a4cbc517132d0dde1bb89c093bf1ae420b49dd8a323ea24ecc0f703fd272e1f881fe86ef0dfc48e83d5101e204c349837693930f9c07182d286ef27244e5863b0c7e0ddc7f1892093ab03e40ff49cb8a8a272c48586d3062e2716393841286ef24744e4837f138a104c39386d30df21c444e586330c8224944e7890b13aa0e9446f824706ee0ba41d7819305da22f42f280ee93ab273c48589cb0c6624744e2837f111606341bc8603075e17944dc49cf8bea180a4e5c5450d8a242c6c288bc93930fbc1f8890b0dde22f24e2c3170c0617d448549c192de249a2e9c2a90ba526f61f68416937303ec17849b587ca3cea4d1c19303f913560b984d492df25bc49b88af134624ea4d8c89713530e2462d49a38a2e05e44cb499f84660a6a4cdc43f0b2d265e21e84d493270fb420c498f8712104a4c5c5171275262617886f90e4d26164b58602898f029c263498187c6) (ReplayFast.packedGroup 6 0x189c55542a781720a9c4538d779a1224aa69dc39f111930de08d82d49867145427d42a787320a9a2e1c3ff0b8526065d08bad04d62ed2153cd3b01720a9c1cc8981073a30da4c0c2a718660e744c04c37921e230407b8a88986702e46bb890f150e02e46bb88e1073a0a9a504c06514112eae61b866f18650b2616483ce97532eac5d6866f175135de1cc82a69aeb08240358d169ad302a46b3803d03e9359e01d80a8995b2f644ac828112d12f664aa8ac5050a2b62540cd911baa0b4a537c3c505990a9e05c8d6904560a6c1f1841d1ad208ac6b3890f1032207408d80671aea223415388c1150203dc0c48bd317b2068a153ca6f040a375c1538d3494df32b411583e317b2341429f8a6f1a2d32b611583e3007a00ec6564a6f9faa36e45374d75814e35a66b383e3083a281648788e1062a316c1228a05050a31926b3c3e3083a243c34483e3083a352654388e09a4f0fd46934d459bfa01940544d418d2e1082512c3ff107a064c5124d399a7209bc1368b989a7331541428b8c9a57018c72c4d1b87fa17ac4188d1b0cfd349e4188d1b1e7d2e062f580fb1701341603281a8996b00ec16645c3854a0c0c69f80f10bca170c0ff4ca99ec639543424b63861239bc1814b1b80ce1ab24c0c2531f2e01c4102476185360a4c0338dcc8e93019c65445c39a223e5205cc40f01710dde03e8247175a27ec66242978a02072211bc4071a55038e2ef898081732d8c15280b903ca0d6c198811b07aa08dc1ce868904320a5c1f9868f01c61e343ca86b9082e0fcc15283e304560b3c2ed85df07120dac3e08875080e1d22071c22b07c6038c0bc85c2846f2d8c05c835b046e0c7c1bb896f0d1e0fcc1ea835b082e1c9c36987971a4e1fbc3f98881054a20f46c388ed1162101c1848305068e1c0c3218511054a0f8c3b08dc701c608d42634377846e0c7c1bb8b62846f0d6c4b78b1b0d1e046c1ad80b916c60a941f1841b0e4e1cb436987970d962c6c1f98d05196a01f44da8c5b18de2e3c07183510cba08d4601823718c5038e16680e3126532d615283e3107a23b46938d871162101c65a8309060a0d1c03c810d0aae144455f8d670ec23bd42268d2d81ba0b32693c5e50cf932d6152830901e204d42528cb511c934161f182a51a0a316c1a88b05111d341616680e3111d20c62f58830983306241bc4b6381720d6c1ea8c1904562c6c1f9868f073a1a2414d806716c61e5435c89ef082e0e244434b638432170c6b0817502ca15940118db916c532b669a83c506b131161ea83f30d1e106460dc7270f2e3cfa60cca0d07aa02e41ad83ed12de104c393879716361a3c79f8bef907a245c288876112292fae31a86370d4639aa597c00704a51d8625b8760959f39546a9825300e213ea418c0fb05e50dde08d883081732b3c15280b907c60ddc167822b165d2b4e1f68389082d2b3e05c8a9f862e228a05cc35b01720cc43478c6f153e2dbc6358c5b0ca6319463685790b3a27e630689b19a4a16ea1bdc68f18dd08de75881b3182502e64d880b90662270408d837b0d1a08da4d8c37b0d1a046c4d88acf0d1a046c11bc237148525be1c4838711010dee4b78ad30173046c52a8a53115e0a9420485f506f627e430a83090bc2177c2ed8d350172003c6e04ad392de046c56989b08ed31504205876897b30ca40a7835896df0e24439496f823625bc3498bd916dd26c61ad89b097b31a4c11b4b6f8236045451e8bea96c7033469a4b5d8c5e05cc1af4b4f8a42199a5a4c5f71a892d06316823306bd2cf62f082d08a5f03bc2f6852e8fc31e2c3f08fac9667179431989e686b70e7c1ad4b2f863e2272539c06300d6076a4fcc5f506f62cbc53985d513f12cbe20382a50bea3d844f38d631a7d277e4ef87a2965708c414d4b258e0613ea1adcd2906b52c5e0ce845509f52c2639386d313a90d6e08d833116120d6a512cd1103f90d6e1ad8a25164a2a7c1f983d508321c9c3cb883d115a2c5c33d4a25915e0d6c5128b25863a22821adc11b06620d6c584c68f052d29ae10e8a128cf30a9433c483195a623c233cc4090bea15141a385b51a7d159e2fa80ee86b72c6c33c835b063e29ac0b583f3054a0f8c1ea8b09045634d42e18fb9059e0d6406e878d0f2a162c2ed821d077a1e5c35c8567082e0dac41e87dd1f9220c2584c3e302d62c144724a6b854a0f8c44e822b059e0dde2f088a886b719e458d811b16120fcc1ea84190e4e1e5c1528a9f107a0ddc4568c5b06d60e1c44c889d080e0d6c69a8a6b1b152c6e08d8331052d29ae2f08dc08cf329ac1988b1b0cf129fe36986f914fe1c6a33cc6791a52228a33ccd290cf229ac4578fc711412c7e2f286048cf329ac198867916371a3c4e04431886204d258bc5150c66198a587c1991cf119e633c8b0987c6349a33cc6791145170e1f1822b0b8519e618b87590e4e1e5c1f6833102360a5c2908a9f0cc618cc2f58678960b038c0fa4afd848e2fba579c40b01e23a52563c62d06bd2ade0ca8f5e94d7046c1988675052d170e1ac835f0b8618742ea8672949f1c4437c8247070e2bca344c22b0525131e0868ab686ef08d40b7835e85ab0a5c4e0837701620b543448a4f0bea2304446818901f2131c453892b07ca12a40f98dbb00de01ac60b8c190932306a527c8c1121e03dc08a84c68d131bbc3444a4b82ea)) (q (ReplayFast.packedGroup 6 0x2dbc70e8e4e8463097420388010ffe1fec3fe88fb133624146e68d7907aa0fcc20b85e70bd21c9c3cb8c79107a19ec48186350a7e345c104810b1faa00941188c430e6615f43e34d359c3a34a47004a058a4211e23d3cd69021a01941024425884a00fc1ac42a787b61c9c6c888a681631e9c1bf8a05016202e41ce86b71a6a26d4462837f07ee0a9c4d4c9a90f1534d605c88fb116a0f541f689b1882626a64d8872681631e9c5028e010662046c4d48675016126a605c8d351352226269ace37116928161cc87a693530fdc1bb86d30e4e21cc45383890f151e9e4d48a050f4d26a607287a7081234d23d3c0b91a1a38743d388b5118226a443a47a78172343470e8e251cae38dc7238e59017238dc1ed80e51cae26d41f28dd50312361c36d87a10f4e399c62d8c1306d231441268d5f1a0d399e18e892c9cc3175425486049bab0fdc4468dd518b636441b587269c8f375c72389b51cbb1a3c4964e579cae38da72cc9311352225a72bcb6f1c9f316c18e88a696df2dbc4534e47926226a618e89a89c6f0fdc47d899b110a37341ea8a329c67344c6c34e258172387435b8d0d18b625be4b7888d0716238270ec0e507ba36da686cd291c02343407284011c030d6c4534ba184de2e82098c137093a04c2229c45308ed2a5e472807d111d292e24e867c843b039405c88010ffa241441e890311fa292c10e8a971faa37ee15580cf1c1537be1f684129bd30adc3394dd7911a1a3c44b4dd5911a0c744424a9787ca03c4263813102ca2a5a10ec4070a7e0834086810b1496087401181651f31373647d8db18d1e241235bc6b71b6223ea6e3c18d0312231a6dfcea903f134be21e84d0843b0ca41e3821d149634bc2634db1863623826bcc8fb133624141f683d50d1e35064ef867c9a73207434788369067206434788329a4f086c10c830497df3d941ba442586b2109411f4ba7849e0c1a56bc52108ed2a2631c867e94c712dc285843d099d26c63698376891712943024395829a01c4181437787ee275216ac66b14c505361848259060503965f780e50cea0b54198814c869f001c089414d823602c2075c14d0ed9039616a839d01720b541ca80eb07ba0d3c1f2834b066231ac0728bbd115e0ddc637865313610dde544848a81cb03ac1ee8ba707ca0ddc07240eb85aa0e7405c82d5072a03ac63786590ca631ac4d8cc6d18ca16743068c650af20cc44d840eb81720b541ca80eb17de2ef41988ad71512270256bc11b01720b541ca833109160d4405881f50d1e229a544c11d0d1e2a222e8c0b50ba11f86439807d113903ae69c82d517de1f841ce80e581720b541ca8d3918de19643298c6b18da31942ce8ad7023603ac0728b8f03d63174244804718c2379c0928bdc8fc30b541ce80b905aa0e5419883771d4e0d4424589c10d1e223403e88e08917046c5c789fb016230fc34788e086ef02e43468d2706ee0b5408d83f5072a02f41bf80eb01ca2e3c6a08c6b1af2175424587e118c204945444d798cde319a6a0c35318823194453827d181103966b3803b00220392693cd79121d325e442807d11a1306e34788c8974f0b541ad839b174d2fbe1cc82d4872b325c1ca842094970f945254ad797de02e416a839d18362b5c7e388f095af2fbc16a80b90842306c1238d27126203ec56b4d27817210841238d2698370fd4210837f120a23ec1ea8c1b08250dde210890511f62214468868f06ed2fbe05c82d508420dfc48c890f0d1e106c393879717dd34e61cf82d4954712fc29a499b954623ea3f1c3d308311d6636b86d103890dee4da83e503ca34a43f188ff0eb10b561bd869305a91d664cd8ea686f70cc44e082d50eb235041bd4825904220940114d2f83ca34ba548c62f1b610dee3ac80b9120a0ff416a868d0d3e10841bd88fa8eb302e416a869f0842243c1ad89a9110d10961ac859306b90b562128a0505a90dee60d875885ab0cc44e0837b05aa02e42128a911a720a9a548c9b512010dee05c84250842243c1bd891888432a44210890e9b6305e468a4daf8bca18220e1c6d70da2070a6d3c7a10cfd368e149829b00ce3582210c317062223ea16ac11b08420cc46d1867505a9368e21088a7114602e445088af1a731a3c7e3442187ba34e41ee88a3017222844578da3080635042104da391460ff405c88a1053e0c4444c89d90db21bfc6a44d9187e61a3c20c4d8f80d6068a68ac50d1a29362e03180a89af31a3c48c4d4987fa03ec7d14d418d1a3f1a1b2c6d50db21a8437f83649a7709ec6614d39880a350269ac3dd1a8132d629684d0995734e45c88c5304e231e264bcc9706220c544684c9791ae0c6c47b4ba7921e03ec5444b9d973a32ac7ae8ba6973b2e74138827d192d30de07b8362941b04745d14343941a238418a890e85930f8c1a182c8973b2e741328b9e9703113477a804705992aae1f1823519692a1e20184208ba7004412942a7936a24b205cc0b9054e174c20088a7054e174c20080b91aed295e29280cd0175174e15385d3080a281633a8331186d174e05c8f3914ae174c1ce8931121e23847b18f9713f634ec03e8b808ba70f8c15383bd140a08ac1ac83bf1a6a010c52b80b91e72206440e88a702ca03342e98022940b295c05c8f391409295e05c8f39121e2aac5438a56955702e479c86891a92243a25ec4bd0c7a) (ReplayFast.packedGroup 6 0x23fa543c3f703fd1f9e1f08a868e03058c55b44c187fa3cfa196c32d09810f2603987e687730f2403f85d507720b4a056c06101590eae38083aa8d5301843544be380d6353a5ecc3e71eb52f061f286bf14d60d825dec1e91c9d2d761cf8b5c934f05844d34bb787e21b1a5d7c5b70ae504965de812516fa04a45db48cd891a2332314ce7d09e90d6e1ad862916fa04bc5f14ba58032002c074434b973a0d2c56c8955172b09c454d427f84fe2f625bdc0b5079d2de66a9829889732e3c632827118a10cae19584b884ff32b413f828315f12ca635f8d06955f0f546c84a5f8b1e178a509cda504c5269e25f8a1292cb2ca44d38965169a2e945a5485f96f62e8c0968bae909b217c42645698ab615a23fbc65906c11fd61ea8b128f5b175430247ab8f561ebc40183110fed1eae3fa87ad061e1eaa3fac31d062e1fd206ac0d5004515b62af856d0bc528862c786a494270ca475f48598aae2162314c35b0246049c5ca44b98c5212e24f8c043155d23ce076814891a70c4c5ce48cd8b1a2882465c32906c10496091811f16f104864658121178204745ca4121824204945bc48cb97c62edc0958b7c86b72f741ad8c6086970d2c4f8485f90be2f040948b9490bf04b40978b78909b318452f8b8e90872f044218c469093212442648579a6e284c1e7484d90be215c42688cc90bf23cc469831b10bd21264658848985f03640f94c1184d620e25d2c0270252031242ac3f51ea1213618683111099212e6178ba503623042424c84910aa0c6442548cb863a0c5c18f88ca9e4710c420d4cb9802232e2424c30f0626212242bc315061a215a790c013000e060a78ac3fb1e291e9e31287a69e3f02840a34f1d87e60fc446442ed861a0bb278dc2d300923d5a176c29f05d93c5e3e98f831bea125a78ac6d30e221c6c0fc82e506e90cce30e83329e2737d479481f49d670fdc7594dc79dde0f3a087c10f1b1d2aee6e38aba8fc31f8446f838111c12d061ce8b409a5b08b46964f11853e3c6a785c0dd02d207d2784c40b061606a24f1c3ed13c52ef65de8b8f023a2f721a7c009069d3c0e004800702210cbe12080130ab60cba77dc03f0151043e00c8013021d3bde6d0832e9ddf0544776c619065d3b9e193899b87ee266a771c3a503c13b6e11088e09daf162c3184ec382d23b0a398c73110793b4e0c98b6e9da3067403181e0960b0f9c5824d0d83123432767c27119892a261fc8a8893b30ff44ec4ecb8a7e38120e1c3f90312070c0fe4ec58442310219fc3d1067d02fe15080bf058d3b0e06f81ee9d770f441e988f89d730e0448547679fb61d9a75bc6330cbd3ad631e86431ee90b6e16d83749b3f16cc6cf45598aae1562759c6d70e2a3062756c29f07ae1a8264dc3e1193527262f089c898330c9c1c28c189d53155c2c78da29c1b158c706433382ae0cfa162c6f50d420ccc1624e9b8702288a4f1c38113c53a5611782929d070e9414c4e79803600540874e758032004c0894e738c8237521bcc38506f134d61ef8d3482f7010c0bd4d35880a1a5c69a4e6f87fe28ca735c327067935061f98d408983130430d4dc587f22a2431c818d1b89399e5df8c75025a316a72bc3271cad39663328e750ccd395e1c08fde9c9f19ac19683ce9c8f006400580e68187145c06147fb864e0e043fd4e378a7e375204dc22d01360a6a712c21704320a4a2acc5590bf1387611680e105a138061ef8dc29baf06345b74dd58a1a381238ec40307be108a099c13308351c3e387871c992f0a4c64b82989af30e9462d4d358742107a698cd13134534361fb87110da60dd40fc824501e20c0a2e8c3ed0f150be617c85d0992f00fc7da4b6f87f218e46e2883c852f01e414b42f38c4a12e2177c2f3075a0bba54bc6330cc92836697852b1b11278e3668fdd0825268e1fb89a293830134759499b83260de47b281fc8ff7104c698833c8fc30e0c1c3891c8f8f002c00980a88f4f18ac2b9437b85a60b3c1b5c0451d890d6e0928b8e854f2f245068bf284630f4c163421d86120c140368dba838f0ffc0fe40e587fe0daa05cc3ff03fd02c607280b10dde0cc44e0835b054e071c686821d07b602e43e38231073a1adc6c8872d0d961c9c3cb868f07e60f94058883d06f614fc0f9867d11da02f403e813086f708c41ce80b101ca1c943d3807d152e1fbc1bd47a78162039408d83e504620e743d380b90f8e1adc5c7435b854e071c3e382311a1a08741ed837f0162079c07287c10f7a375c44b83ed082e223c39389e30f2e14fc41e8894854f071c4da87c71259071e3e38d0d10e6229c45780b90f8e08c41ce86b71a1a08741ed837f01ca02c420383f30d1e3644153872d0e561e5c36586d1107a1f343e887e1115222b429f84bd0cfa345c104813101e2042c0c38fd5017a04d40e384a50a02110424b8fc51fc508763e380e501621bbc05c88fb07da0d6c1ea80b104620dfc6e684170e4e1cb41ce87970d961adc64b821d11411f1e1cc82308f4f101c3d3437b8fe60dea118c0b101ca1bbc70e80b101ca02e469a8e2504621f1c3fd810d13351fee70e8b6f18b60c743fd4b6f87ca0394058840703ce1fec18e8a551a6e0e243e0837b111d1fee40e88190ff5266e1f284071a2e081429f8d0701fe059414c824d03511fee1bd892a8f8f387469a80e51c4a02e405882311c3a))) (q (q (ReplayFast.packedGroup 6 0x165453082518cda19ac2178bae80bb01744a6419180ba06444a6424f89d62c9a0c8ca6d04ba15341b881ad03223d9c2da8251049e19b43358595085a36cc12e8a550b3e1dac6cc895109ae1dcc36089650e8e388c53d4965893229d23a3c057137e00a44b28747010a06bc0d4814f1f52119c50747478236048c3a38a6908ce073c507496592ca017c5aa8467168d26fe0418081035e06ec0da811b02461d1c4b2ca3b08ce28e23a3ccb90352044c0a789be86e306b40c88f670b6a19b43358595085a36cc145825d15fe2c0c2a6876b1b32388c24c8af708ce2bd20c8c1ad051609740c8837115dd064612e83710321132e6a18f0e8323259458e8191035e07040dd81b5161a281c51884cb1add06464b28b1d1592167c02b825d0e8e06444a847478e8e1d143618773010601ec3c28029133a2c54503835706f9064626b8965163a06b402b825d148a28c45938b211c462c345a1899d0a9a1dcc36080830052281c1ab819096873ba403d4b278cd619a4324c5b50c91291626d805f161a1934590496594ba097478785791c711df60248ee0835b294402e894d035a045c7c641ad94da097452a8965035a1df24b2c02d0b7106b602a825d1f3a29b40d68a550ee61b0471e876b1b32381c26f826305b22c644eb899d015e25941b98a3100d628d45838db5196e135c08d8dad010200a45034a358cda19a47cc4965963219b43348f6f164116e62bd84391a863c320d6ca5500aa29b42d08f9d04ba381c4b281ad168604bc2dc835306a22db450d85790052261e2df8de31c9d16e602a8e0709be27b42ca842d0cda14c41e68527042e16e45b88d9f166a3ba471e808513660df45b4895b0ed636646da818d148a01ac4c345b980aa381c26f89ed1ece18cc1b985b9148a01bc4c389b31dd238f24c3c05506fa02bc5b48d7b12b6053c3b98a1b0d8200a404041ad94da09742a68a6d04ba3e7402a84df12ca3d9c2d68a3504c60b647748b2706e638f43b58d991b6a355426b839d14da3e744c381ad12fe35f47ad4987947635f44c341ad80ba097429383c300d606b46d68dd102362b7c4264dd1810200a47d28a111afb0df47da4b2780aa38f44f98b47137604bc0408085005206bc50f835106fa32444ad876b1b3236d426b818d149201ac6be4a359ece16b42d784df13b62ce45938373025e28d4774806b00aa38f404089a1005202bc7928a0a92cb097402a8e0714da137c7b3826305b216846e8876b0ee61b0471e8e290b5e16b44b289db167226841b9813b015e28a451a49659ece097453685a109be01547038dd10ed61dcc3608e3d1c5216b42d78d991f3a01742fe8d5508ce137c5aa896513c20dcc09d80af1daa28ea6aacdb509ae168464f8d551c46292450f89f300d636b2714cd9913da26cc233845b027602bc5a88b35196e327c0358a449ba309747bf40459562015456c8b5f1c0e1bb43608e3d135601143a285a5042e10b4233845b16962cb424f8c9f13ca28fc714806b004e00a44d58dd1142938a6558805515b20f2c1e1830516be381c24f86ed13ca1b040358e3d010238a44d54fb58cba182a7d6c2b11ece015456c85af16be116c59f812f0dd13ea60e081bb14213e96013802913053e7602e82989ef316847474c0f9a9a3882279ca9d15fe3ea4703405d80ba303c2798b2c981f017412e8f8d022e0a345588ad91b3219a403088391b6a381c16c8f9d09ae383c5af44f3851a0a4402e842f15f22ac41b38a3f0cda14c41e68527042e13cc2318c0f06d2367c5b24c0f8b1e1812279c4591ef101767c68d99022e0a4412e866d0cd229542a6876d1a9a13cc7d685a1181e017433585270cd214b4516836914923e9451a84f700c2192470385ad14893e963368531079a149c10b842f0b66367c7b3858f0b2628c4520857f148d303e6078a2d1f4a0da45244fa58cd2119451a8061107236d470382d909ae383c5224c0f8b4219b4334805d80ba0d9c1b9824b1c0e2bfc58182d91edd13ce12e828d0a9a1db46a684f30b3216846078f5e89e73e3452a866b0cd23e947d68f9d1f6a16cc27986489f6b366412e81171c0e092c16c866b0cd23ed432485ad14e93ed6336866909ae11447da4f9d85223e727d6c28d14a1303e146842f007e19b4335852d042e3d9c2b98aa10b2608cc55e803713fa03fc0e5814f09d2303a7d2cfa508b23eb27dacf6f16693eb61468a6100c229427d4caf100c22a727d2c28d05223e8e7ce8a509ef30a44232842f0cda19ac10b85af1ef215ca7ceca5906d229ea7ccc5af0bf137860e58de09f1b09743b58f7f8a9a29b27b7c5ad0bf13d9e336866b042e10b42ca85728aff15fc21b4f6585b217e27b0cb691c822c527afc59f0b422a927aec11709be2ae424f8aa4938f294452a84df138d3d6e5568ad509be27827a8c57b0af22c727a5c26b00c202aa6cbc2bd1b2d3cfe02c826b05be02aa79ece13193d3cee34f83991bf13cd61f081f49e2b16c414a40ab8b4202aa75fc3f107a20c9c2098f150e4d369e1fe8d850bd61b6c6d347598312361c1c28758845300d42c3822886d70d4c1b54e3d804e09a471e4e4f80aa09a40404db58b5636d23bdc0330ef5375e20582089b4b14ac2674d91864e375a6a7c381082932b62048684988f0ffc1004c21874a2d3a344c39d0d110b9e13e82e6956f09ac61048ff83ca) (ReplayFast.packedGroup 6 0x7ac4b641d78ede1c1c3b58117056201741e583c30cd2141418281d715823244170860111b20c843478b768a0b017438141d787960f0c18281d70c022ad423182e104c625b20ebc05d14a219a4170826311b219dc231897a83a7196c32840878cda297a02fc57b006e021c6a685511d39000e00181d30a0a017c59f81d7168a161402e82110b1e2b44141828104d6258c57a8aa9007e39b40248747168e1fac50745858006181402f800303a6141459f857b0b3e01745688283050209ac4b18af5155239b42d88b471dfe195c51c41d795a20a0c1408963084e2bd202fc7ed00ba161402f82111356126c390897e80bf16143f681d30006113c02e805f15b226ac24d89e50f4a2ac4134826712d2075c57c405f8fda16140e987210936167c02e89e911ba27442d88283050225144e98e6d1dfe27cc4e18ea500bd1c860e98003089e01743d2872110a62a6c141828112a6075c54e485383a6000c227805d04e209ac1378955158a075e031813903ae3bea390c99504d626422c2c505093600cc3f6805d10a62b64096858513ca1e9455845858a0a074c134826712d22be4213858508721ce439084a691bb27944e8826b13991fb6282805d09321fb45b4821113662d7c429c59f19491fb62ea80030c091fae1988ae28a0b141458841d783ae11ba282c0031616074c02e849909362c644eb87a50a090cde6cc8db50c72239a0e9c1d30006124428b83368fd3017410889aa8e8701745b58211136d16162bd858516c1193628e84ca8aeb12645b44543893226ca19bc05d11c5074e00181d28497285c108898283a7113c237400380ba19ac33481d30a02000c536859f066e164c77e8cb50c620d4c52e857b1b26397c3b58a03022e366464f89f70aea287c73e89fd00c2092c6da82d909ae383c50d85eb0a8515d6280844f085619b433585270cd214b431984d906d213d43f588ef0fd227f46d98a1b0bce2faa19bca6d0b3e000c0e9844f1ea21d0c2e0876b022e366464f8a31163a140429684cf00ba0eec1e38475007e15d4503864d066e2bba326c3cb07861934758813d138d1d0e5368f5103a6140429684cf0b3e000c227805d08ea1d0c2ba87ed1cbe28723f6ce891c751d0e2cf8501089e149c29684f711d2136c5238e891d1d0cde1ae833711b9000e0e98501089e000c23a465186a632d4318443b92da0a0c56e400380ba000c77e842714da10ec3288a030502280221dc003084e10ec536465194da167c16b4003800629b22bac065007e01741dd81cb1df6363409f81f283ab0174024835103aa163c4a68f2880073d442cf81d31e7a000c2ba85a78b4e2a741408a9a8b4f09bc1358ac48aeb15d4513826b145515d601f805d09663ac2282caa104d62b22001c1d30b3e019c001803f00ba14143a1400383a63d442ba8067007e01741e583c30b4e19345248a31000614160d784b30151000e26c80030a0919360338eb1027a05344fd45a783a614047a886630aeb167c0e9805d1cda39f42ba8c9f145a0a0451545758b3e384a21dcb2715dd0bfe0dc874283a729a423682ff04fe14740e982ff0aea29b42bc843b0a3a074c23682ff00ba0eec1e1866916ea25ea265cc0911c110ee2cf85c10eda353402e83bb078619a421d8b751645074e236857514da15e417f81d30ca22c842658e8b12f1132e2658b028aeb074c2ba8b4b16c219345b2457585fe074c2ba8a7703a6169a39ac057005206ec04145a78c9a29ea2bac05d07760f0c57b8b5516a6192c5ab8ad5083e0a045a144cb8502295217fc1d314f619542278b4b0b3e2c345a5857b00ba14b42598475084e133c5a981d513c228420eac03f06a207543e3818083a7113c26581d31696291423a41d38996169c236885303a61fb44b441d38996214c2d3805d03a601242ba82ff14d9074e26588530cb6169c02e89f516c2285430680370e6a366402f8951147e135c0e9865d010e2d9c198866f16b6163c120800b8016001c0d449f58b4e15ec17fc2ff0b75214e32d8b1108da257458e84b300ba19a432e8b230cde2c5410885fd133a2b2458c8129050619dc42949e18e7600da3f6c57b1d1216ea3c2c66f16cd195e709805e899729a45368785099611b413f44cb8b4e364c3b68d4d099611b478789588997017433484cb0a8712a447344cb8b4e364c1b487730d82278433b8a7d0b4e364c3b986c106d22784236842b0c02150c2658d930eda15ec02e896d0fda195c4ba44cb8b4e132c6c949e1975e27842ff8a7493c301745b98ac308da1e94575897b13ea278401684e6975f1a3402e83bb078619a42588b759812107c470478580ba0eec1e18b1115de1e145918b27083e2b245a1c41109622382593c28115911e165888b0d0b4e10ac02e86010bfe150c58a8ac9163215dc3c282810eda1fb432b8b1c8fdb171c30687ed0ec9291601f8b0d0af6169c2968427099e2d4c2dd876d0ed635346cc803700be284451d83511bc1278602b805b13c211b44a2404980923b624f6cb6d1dfa286a4dfca171dfa2daa4b2cb231c422dd24a6c3cb07762532248c05d0a621244108848e929b04fc1694947893227b23a3c05d07960eec11d82410b1e0b4a275c2170b2a0944558805d0fa62b641348fac86e3094454d41ad8e062a820c8c053036a3baa02ec19100ba09744a38a6c832329740c881ad042e)) (q (ReplayFast.packedGroup 6 0x9403c805f010e16dc03a8d570a2211e2043c08700be009400181ad0aee07ac5648aa100aa074c39f82d9146a2c620f5c003010e00940d68f0f1a9a1db44ad8a50835b2c4456c8ab1005a160409785510871064613885a1025e261a043c05f00061294248805d07960f0c10b8087162a07ac2c785e504a22b240c8830515420b8446a408780be10bc0128003094a12443358217005a06b45ad858f010e3dd43f4825115b216642d78ab116be092e1708320835b0094016807900be000c25284790af6365439e8d4d0d861db40c881ad1c7e092a0d6c57b032206b47868ab4835b064402f8025042e09442c98b6b119e324432a824f0b0a2bea0c8c19100be009410b8ad915ba09c42c783708323017c217802500061294248866b042e0a0c1348b5b1562021c2db8f74804b017c02e8217004a06b40c8896d12ba08442c7824b128209444aa859b14ce254a0c8c19103d629c4125c42f00ba19b433582170422163c12885730b3216bc4d98ae114ce2ae20f5c42f0cda19ac10b8b151632163c2d785728323000c252849100ba085c0c88b150422163c043899d04a22b241588aa104d604b41708daa8323166c02e857b0b761db46a68e8d1b5206443a18efd049506462cd80030af616ec3b68d4d1d1a01a401f842f094a124402e821709fa00040c882110b1e09444ca8e85132106461dd89af032212744f441ad804a10bc00184a50922017433683cb0cd60f0c296821716b625a42c782510ae62b6455885af16be0c1417088d508ca099c57c81ad099e2442012c02514da297402e8703000615dc2ea842f094a124402e866d0cd614b410b86050b5e15cc2c981eb15362af423284cf0afe00cc39c88e30a9e1de4305869f0bae0c6449441eb8b4207ac1358ae5006700cc2bf41eb8b4216bc2bb866d0cd216fc3b68d4d1b2a00047b280aa804b009402e896912e225742bb81eb1d421db46a68d9500021c0c4a9895504d602ac16c8a3483d725a42d0859d12a625e403a8d62832304e40578dc10152008c01bc15f1a0d00ce6a6876d1d4100962ea85e50916000e0018a650066009421d8b2c804b00cc0018b2d00660094588802d14ca017401b870315f22b645af8ab10b4a0b843c4846103822d2a01bc033006e2b640128b5f162206b42828b61156201547038c0f0dd500de56c82690a0a2ac2012c03314ca0094217866d0cd6085c2d785730b2617fc3c28b608067299401280030cda19a42bb803700662c1c58c84630b5e25742fc82d903a614145504033806e29940c8803283ab019427f4033800600cc530805d0cda19ac10b842f08c625c42d7857304fe164c23084b103a900ce02e81ad0066118c4aa85050962075c23081d58a5a133c4754033804a15dc0018961006635343b685bb0b3a3d7c7368b38832300dc53280250006064459a81d5035a2cdc33785ff16750756001807915e20a1423a8b3500ba0eec1e186690bfe107c3268b3a832300dc53280250aee01740c881ad03aa2db43818ab90b4207aa0e9c27103a5075633686690b5e17e416c850503aa0a0c5ca41d594a2074e02a80aa832329942308079006e299402e827f03aa16842ce836b1a9a15343b986c103a62bdc5568b55032239f451d436b80f209fc74c41d580f209fc01281d51a9a1db470841d580f209fc21780250aee0174336866b07760f0c33482170b7e1dcc36081d316a216bc2b985930bfe12c45ba896483a700b47108da903a6227c0ea8a76806f00dc52a41d580ba085c2c98efd03a9074e02e8aef160236a477e8a02835b017433585931dfa074a01bca6500be118c532805f0b3600942bb805d006e257414185bf0ed6045c0d682e104c500de532805f0b3600942bb805d0ef610dc01b894106d625d439d805d09fa000439f870312a500de2bb877b0b36175402e82831c821db46a6803706d607ac53b403780ba0f2c1dd82d3100a26dc01b898306a23ca221bc27f1c821db46a68a65004a15dc21b439785b20b843fc895283ab09444fe405f80062982019c003160e14b42138b37006e282c0ea846d099d0096001805d004a2c1c598858f159a2cb40198961007e0904198839705022bc42138351166e017c505439780ba08444d08b2d159a17f459a803312c22884158858f007e09041dd83c30cd239043b7870705c6276c031813d0c0202a459d84b1072e132a019cb2d159a0a0c0198e410bfa2cd22a8c7371c9d00ce2bd805d042226840198dbc804b0174336866b042e10bc0128b1116b608442c789ab04a215cc56c8033156216642d78b5f05c20c8421dc46312d10c86134812900aa3b347274025885e0174336866b0a5a085c01285af0ae6163c2c9846108c612c4267843b11d5009610b8025064209442c7846308750c8652a81d784d62942012c55103ae00945b484a9010d00962cd8e410eda35340128321005a118c4b64321804a0174190823f0b2613f45b5458583222902190c03f0641009602e8f8f004a36522a8c217162a2c64564858f04a22a843bf805508c625720ebc05d042e075c7b08e410422163c4d98251006616e455c41d780ba085c0eb8add0422163c4ca8251006616e454d41d78eda353402e81d716d208444d980331b5213f44f6432180ba25b46d481eb137d075e2cd842f0cda14c433583cd0a4e085c0eb85b31b3e3dd42c98b6b08c6) (ReplayFast.packedGroup 6 0x1f4400b882b0b223cac3e084370f6d10e66ee87f31e72204c3e8855d0042005c007801d0562090c1108c4106361edc7bd8824886f02a403e8b8a883f20ac0ab8517083d10ce06c81f4883f10b421984d0879b102c7e442678966099a1b5c52106d50f1e2058a2e872f0f545694371851e1ab21b5c369085a10cc3e889dd10550da634e84b10a950d2e3188666866f160c6cb4325880e3f22191c3df1c3d0b8e2038d1685af1264649427f87ba3cea133c42f085a3ff2128c40b0d36093e1ee842284971edc058881283d700ec24941d38b3a0b5a0d6cd991d0d063e0e88d0482e70f8479b40878a76151a02fcc63172e048c5f2405d8b0238d2022c045182e1374640404589b6136460e402589362fa2001c02500ba000c4e080450c5e021a022c05d0006017c0228595009214b42698086808b000c022808789523bd2022c05f00063d9c02e89c1066211a422d804512b22be457b8b0115e215e402b818f160616b42da8aff153a1dfc562404580063d9c04385b50b5a11a413f8173008a25a20b9c00308d209fc7b380870b6a16b422d805d13820eec1e3835d02e606b42a6876b022e074c5528b35135a2b320e9c3cb07860c1452a80031ece16643b580570ee61b0408b805f00ba3d740e98ab91c7a38a20e9c6691c0e2ab40e08876835b25844aa897112a601843bf4087800601744e08d7f00bf017c012c02514c9017e2338002804b000c043846b00be000c7b381ad03a616d42d381ad00be009402e80031382074c31786670a5a1ac47b385b50b5a16cc2a6876b022e2954279869f0d3a25ba0e9c1ad004a07ac00141ad804a021c001859500ba14b421381d2804b017400187d30b2a10b4336866b1dea00946d98abe804b000c77a805d0fa62afc0018ef5010e11ac012805d0fa606b42f08b4c835b000c043845f08d63d9c2d68ef500be00942cc805d0fa606b4213824f0cca092c34e88ea849f2b1454d836915d1092e1358281153906b60d685e116d506b62bc85bb0bc21dac5988ab5192236640308e1a831f183470d87810c45017e0438025000601742ca87d30a5a11ac5ad805f084e012426985e11de9017e0438003086e2cb47b38595085a19b43358af9031e2ac46d9805e831f0da424c8b650b5a2d7a043c003010e093c125824f00ba000c2ca818f009227041a98087004a3d9c2cc87d3056210b4336866b035a2cc459b8a0b042215e401489a106d62b3414181910b7a2a943b78db30e0e2cd419182e305b23e5c4ed41ad842e000c2ca825114a2000c02e89c1049e085c2ca8251035a0dac293842d0cda14c41e68d9f004a01541a58ef0849f01740018087004a1f4c1588f670b2a085c4b68961042209442d7894112aa25a44a98971025a09ac1cb8daa831f021c0018595085a19b429883cd0a4e085c0c7896112b209446cf895306d225e20c7c08700063d9c0c785b714c1063e0438003031e092e2758b2c831f0dac043802500063d9c2cc805d04fe063c108824b13422b345788aa5004e0c841b482e1167216b459a424b86d6000c7b3859900ba1f4c1588595085a19b429883cd0a4e085c6cf85af049e0cdc1338ac515fe092c54e426784ce2a6c2a6876f0ee61c1c3608325071201ea133c05506d22ba43748b70831f017400187d305623d9c5988add156a16bc02a86e916d1021e22784a508ee063c1b580570006021c336842d0cd616546d9802500ba099c13f805f09322da41088ef91365099e252866d000610b43358595010e36cc32e8608831f19b4001842d0cd6165420f80878006021c2278025094a01743e98b5b0bc2063a043c08704ce000c012805d1382015c0d68ee906d602040138543042215d21b5c02500ba04bc0958add04222652043c02500063d9c02e89c10b5a021c02b81ad06d62ad454d8211025e0cdc778436b80ba000c4e081ad1ece16b4012834b14aa04bc7748e4e8697000c2ca805d00520cdc1088c91142e0da40248afa866f000c2ca805d004e3e94024824e810f000c7b385ad00ba2704198895512a625e4135836912b20d4c4ba860d119e15e46924025894a000c7b385d5010e0dc4012896100ba000c3e985d507960eec169842d0b2a3d9c043837112d215dc1b580af12aa1664334844f0872254c1a5826b1e9616b42df82d912f21dac1b983371292036c5144439810e0dc40018595085a19b4335841f9b66099a1b5c95512d219b433589451e7e254c2db8db306d625821b8c05d00061f4c2ea83cb07760b4c7b38437083e16c41b8843913b62cb45668aa50aee3cfa21cc41f00ba000c3e985d507960eec16983711ece16b42d88599093627344f989e511ba01842bb85bf0ed6045c6cc846b1c363d6a20fc05d00061f4c2ea83cb07760b4c20f836b06e3017400189c1009a10b41e3852d042e0dc220fc437083e2cd221bc45f0005107e2ea805d00061f4c1e583bb05a6000c22f805d1382013421683c70a5a085c24e89db06e3018c09c80af1b7602a46bd8b0f13e205521b5c49b128d0d2e4b08267893225c20f5c05d1afe2702043c5d5010e07aa127c99113760da44cc41eb894a000c7b3802500f2129423b41d38092134a0d6c07907960f341e1827f05060d2a043c0031ece021c2d685b10baa145c77a8d830cba3e8a0c7c18f1de9021e25287ac80bf12645af40258b5e1812001c003094a))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc24c8edd0b7e32040298773183a1b043bf8085181a06f472984e9191121060de81b7181a1dfc60e4837895a3792418c4c911991ec613b87b085a30b4424bc9c1092d20763178b4e8ff70f443fd47fd87ea1ff23a0c74117b11de634e881c8b4f1a743bc441f87a2107a19ac3350b4d08de0f38236900715dc715477d80aa38f2345c3851b21075601e81d489f314fc27c45cb88121a2a19cc1cd0ef908a619c8228855b0efc1564485890a172a001c003151d02b612f80ac858b0f5c162436587ea0d92397c3f514fd0eae39783aa87830ea41e047fb87da1fea3fec313149d1dbe1f2876e8fe70f444f147d787a2395a164c00305911a1e1fe883084eb0ff468e4031806209d21e5c3f718310ab61e582ac8a5f1a4c29746458a7a191434347d582da2c123d7c4050d2e0c2a3cac2a51391161606d8b3c86d71ebc3dd8803002a007c3ca81a31cf20dac3eb412d825a16123e6c409079d13fe1f384fe8f731f343dc45a587e23a6c4d1433f87020c9c19f421b8432086c2d247cd83121f5234cc5fd060d0dce1b98bda8b4b10243f945558c42187c2aa45878d261b122b8c4b10c1514e629c86988adb0fc41c48a328abf37c43e640e9842e30fa006c00d073a3892006c25d0432005400f82171be2003400d8e2501d231bc6288c6b1882194c2c38c6d18ca233c3b685a518ba0dcc5ac8c130d52317a074c7b3063a1ff200dc219042e2aca006ce250abe15c4318800d042e006c32c856d108203a441b484184ba10f410c8217189e31646478e9f18fd15b610c8217052a210409f80d90ada182a420c55f0ae218c410b883783de13346278bc7191e31bc63f82bb1285203e18784128f2b079c3ca47bd901e1ef41f687d907a228ca3cac669081634da3c9c5eb01fa3e2a37bc3a11c490eb61d0866684631e4c3ca86f70d7208c41d6841490570e947124789874a1e222aec55d1b39209631c899a903b12c430448138c720de2405c53d1ce5200607d80f90fa91fe61f889a88fe717d41824379864e0de23f6c3811dcd1a2e2fa868a8fd7131c74b47dd8612349c26341fd92e607f2008c011000e1f723f4c407021208121e3c541078d17de31f85f719591f9e1878d9c8d2b1a5428f8f928fbb14ec39c8105040d1f4668b8d750e4113e625f819f09f1191632386450ae51f0e1cf81dc8f83134c4ab84ce8f6f0c5c622455d8aba1c9a2cec68f0b391e9e18e8aae801f14ec64e800f04111e2605081e28f0b39dc237409d813a024401147818b3e15ec2dd477f815e010c007477b9a2e0ecc0f945e38b92178a273c05109cd184e2e485af0ae5131630984c50c611de628e865e8eeb04ec6e945cb8b9602cc240400f801e34623b7c00f16511d1e0078bc08e87003c535473d801e215a35fc00f0d7d1cee00787a68e73003c5874737801e3ad2263c00f098d0ab600782ac8a5f003c2974721801e1f0a299c00f0a65141e00785068e0f003c7ba46eb801e25aa374c00f13091b0e0078fd482e3003c0b846b1801e3f8a33bc00f1ab5032600780c88cb7003c4af4657801e36e2328c00f1b6515ce00785728047003c01142798b4201542be82790056194404183851d563c32328c57d0ee9193629e86410d05188e0978ef28c1b0e044de433594b20cd453b4509871239ba160c03d00ca053c0d4850903010af600182bd150626541608adc8baf3ab439445b984ee097c55845b38b3e392215fc12f10810af600182bd057e2a4a15ec2bd057626ba2d3c003149916062c08039057a3fca15fc2bf131916966a68e02883f0e3c20f459d93de344c4ec4593878a0edc1ac458584ee35ca06ac00f019603522c1c00f01a2340a2bfcc15172206c460244b9897215fc5cc826918a915fe141826b171915d60b58f6c8adf13046888d848ad70c7c20d4565863a1f8a2aec79709811546084854f880e35622a3c3d1071e105a2a1c53f05c514b624c8c868a0b100469f44ff81ae0b32249c4b30c1109ce441849304e609dc12f8cc68927124c1308d3a89fb1a7c3f344f3880a1a12275c69f1935135600182cc892732fc1328cd486d3147c1b4400f9be2003a248c68d1e6d122e34f817288c30284741444f94462eda21dc68d0c1510de28b865e834b0af40d242e382120b8a217c00307960eec167442d877a053220fcbb71a262c4a1b5c18901ee2f4a1a2c31717b90abe2a08f091bad0a5e25980a3028d099e205830a84970c5407d82ae84870f8470f41c987ba1a6c2028f8681d718bc28d84d48043035c0a2401d87de104a00bc2210632328a007c36b01d61edc00e87f30f8201f400b800f015210dc40e831f04960e341ea841f0042104c39586d10392140456d40eb803a10dc40e83d50042090c1b587c104ce1b44395841708261a340758d3884cf107c217842d096611cc14b846e8487007421b8345103903ae3f9856b0aca15742b7831906262a9c33c880a803b0074133824a80430fbc1f983f1101620dc37787dc803b03ac0108017001e00743e88d09104903ae21b881d100203ac18e82670f6d03ae198800f0aba090c620842d18ba16242178c5f04ba31940758dec88730c3c14f80fd152910de3e8856b0aca15742b78ddd08722a9c21b8f4f1e561edc3f98565002e003c3e080a900fa2e3c12f86ad171910de2b2856b0ade157421c8aa7001e3ce46ee82410fe6) (q (ReplayFast.packedGroup 6 0x32040228c8700aa313401a806d004901560138c57009a320415f8c6c808b00a42338489090e32245e28c91008a313413e8495035e06dc02b8c1c808b1224233843f087a009c62b80790052012c01a8049002601c40f0878702f9009e01485a104e2009c02286bd0d7635c46cc8055087a01ec233845b0912121c6448c81178a324464f8225183a0ce4626407b80aa10f402286bb022e098c16c802700f200a4025807b189a0d443e48c6d1a123da426f81831e4239945f4407b808a1b043b982711e31015602286c10ee609c401481191ef23252022c0550089015e0a7804b087a12243c38d8c80ab009c13880290b2a0d44636877d178a015421e848912ce321c0d78f2680ab085c014802706a20df4648857718da3cfc5f4877f183a256c3b58d9904e2168477a84c91912210464f84e8804f31b463d828500f200a402a8bc5004e315c14c85a104f21df462686c11dfa01ea013c027009a320402b894b189a00d4036807117d230740da80ac80ab00a40428055009b01d4026408580f231ec62b829904f2313410b8efd192a15e41b38f3f183a1dfc5f44055990231ec1428055006a01b40388be9183a048c0da80850226322202acc8118f6086402a8c93050a01e414d87a517d2048c24d8085190e119c644403598da0a0c0268c8100ae167c10c80290b2a012463d8035178a009c09480c50102324436087731d1e325408c85e111e900d6640859f006a30740da811305fe3222089c2830b3e00a42338831190e32443848f26806b0a0c014804b029e1dfc0118be90246021464484c9039e00d477a40859902167c03c80290a02070423b808509121b0408c807b8ee63a3c64a40558506167c0148113191207046c0876b0ee636643608c9f093e01ec60e805517d1012614580488227119c296404d809a31b202ac77f1789013622d8c87009a117464485b70506188c10c8029009607040db8c7b183a053c3f2802304b635842638fcc809b0134029c28318d9013622d8c8708ba32242db8029009a31ec6368623036e30743f283c904b638c468b404d88b6321c22e8c890382188c63640458106313201ac8ff1b1900be2ca8048805331b4646819117d200d4626802900a6320401784d708d2321c026804518ae1e9416b404584d60112026c25d051a315c022ccaf1b6900be014846b00a632040148035189a1654026819117d232340178ef5008a0974148828d18f6315c1b3854d183a06b43b54045991a3204644859f181a015460e8045193e06cc3a287731cc632542138c7b03ba21fa02ac241047e32340318a7914f6015475883e3042e198c3138349157e17843758a810226080c5bd405580aa31ec140883711d5015605184270f22315c13585a711d500be646802900a63204644859f03222fa40318035189a16540268c0d00aa0a442138241192a0cc42bc85bb0eda1dac3678d99193e307475881d102722f14017879118ae09ac354814b02b901566468c890b3e31ec14082ff0a9a30743b58055035b029414680a717c6315a02acd7f0481014e22f8029981a2e6c0148053035a320422d8b9b18ae01546468283036106b65cd805318ae01546468283181a00a40d681b1990e04bc77841ad991a0a0c0d68c0d005232342338aed191106b6646819117d200d46268c0d0052014c62b81ad192615dc2fe8c90835b168402a804d05c21cfc1908577178a324424682cb0ee9014e6468283181a00a40d68c910aee06c4649859b00a6320406280570b7e04bc3b98c870d82119c7258c8880a732340d88c930b3606b46488577050600d46268c0d08b616fc64387730d82014a0d8c1ad192232341418035189a06445f48c0d0f4a0a2c63d81bb09d20a0c2cf87090e6906b601a8c4d03222fa46468c0d0362324c3d2828b18f606ec2fe8283035906c664682831dd232341418035189a30340298c8708b6119c6408c8900ae392a029c283025e12640428c8103763b7c63d403583222fa46468c0d006a00c42be827718ae06c45cd833719221634273876d1ae224fc3998bc50562011c24687750bc6321c0298c9289cf00c462b8c8d04ee139a19bc03118ae323413b8035066e35c43b684e79c92166c7188c928363323413b81b11ae21db422f85b3190106c613b893f0e660cdc5e282b1192212346ff4191836206446268c8d04ee303401a805109ce252c2c086bd0d822f146488d710ee6163424687330562178c7728c928b0332340c88c4d04ee303401a83370dca1b042734191981a064401481b0832306440d8cb9b08be320424d8469190d06466468c0d024602b40dd81b118f630740c88c5709be1bb43608e4e83230a2c76f80710d5a32042d88190815b0a0c05684e99902116c0d6c623190d02b609180c5093e126c0564191893e324a041cc6d0063020c5cd80311902064422f8c7c8323097c74f8c8c810732340418c7d0b1200ac02a85a10b021cfc0c880ad9922324c2fe8c86810700ac0188c81191a15f422d8191190d00c60308c8d0afa02b45cd802b032200c40418c86815b32342d584e9190e1ec46468083978a15f42d5806104be215c5cd802b10ee045c3af826317d20b6409d80af022601ac60e81ad015a020a43bc57d1c31215e2be825f1d26214e08b8ec909be2fa2274c5ab04be126c5f48c8d0afa37b43d8876b1d922f12029c59b0432) (ReplayFast.packedGroup 6 0x143427a8fdb0a6a06842d781b508fa003224ac19b0a2a05ac3e144899be220d2243c4bf033e059464c446b8be219320c2c18508cf37c43e74185830a0f2222fc70106d606cc10242af9be220a20c2c1851be20abc22ec705105109960f983b306d608143bd819904ca06ca1b5c1050202008a157c2af03090d9e0b681f11d860d9a157cdf10f6a0dac3ed88291be20abc2c887d510361ffc22dc31d07e22c243f1436b9be23b0c414816d03e20d9e7d783b5019e1c040d980230766146c1abca7304090d5620381ad04090abe6f8868d03f6206c347883506ce1f6c058881110521f543ff8279863a020a0fdcdf10b2220a20c2cdf1030a1efa0c5c3551d2d06166f887cf105209e441a836b0fb606140c582af10361d5c36e83570f6a03e40fd435787c237c4617882285d703a40f742799be209e417587da85ff0fe431c818d05fe0e14193875484f337c44da881104f2206c347868a84cb14941324355820a0d5213ccdf1079234243ff8f7b08061ed41ab87530dfe0f846f8869f1b8605cc3f8880901f60a7c13c43c99be2208a10bc3e10806085a1b5c69306cf03bc2f286c50c6610ac27087530d6a2bcc25142e9848e0ba21abc42b031a138a175c3ff05d61b1a043c69d010d0d5608080e91f410d26347854683ff03e40ff43218d3a0c820c2c2af030a2eda19cc18d0fe50cde2228fd2864314ec2a441ff885612840ff42ff885618e427242eb8dae1acc15742e7814a030a170c4bb019e037c034802285af028c0ed42bf8c3a298a157c42b0316138a149c53f1ea50a06117829a84db33fc5da826d199509e61fa8247062a0baa13bc43d0a3205b44ee85c50976033c04e847884d712a423c4265839e3a8c05d426382be073a130c3d507e20e2439789c484b70f9c0f9423f8d2e13ca043c51f010d04e609c8d66806715f413b85bc801b00340194235801a1912112c00d0efd00460068010813b003404e421b801a184a007c00d001d086600687ea842f00343e841cf801a160a06ac00d01a9070e006876e838300343a341bb801a1afa0dac00d0e7506ce00687388363003439b41ad801a131a0d2c00d0a5d0646006872083070034299417f801a1c1a0bec00d0dd505c600686e882bb0034361414f801a05c2089c00d0d6103a600686768193003406440ad801a15ca011c00d004502ae1fb8e330825007e25a8146801b0864074800c803706cc0de8b88802b0ff468f400d803602ac2af8df10dee005400f88191056003434682af106500360068d091041006e05680ab0abe044c00d814f096238ba0a7c6f7029e057410d8e79100e2f740be80fd0f5105f607b87d882bb086c3d5414f8dee005400f83e70fb2086c0d18e7906d6053c3d9831710021ee45e9414f9cf2005400f81a318262f7407e87b8822702ac10c82171c4a0a5403c8015074a007c0d186f71be220cc1ce837f0fb21ef440f8815101a1eec34581c30312205c0ab8c1f0cb23452062c0a5029102b641580ab9be21fba042c3e5185d020e1e885a480f70984665405d99fe33241328cb280af0e943324055864e1a82029c24717e1013629d84ad06a90126117897c808b06e40da8b96806b0f5428440338cee3452018c7030c5100be7b18e550d0500b630485c90c1500a611a8742804b0a6401f8292800300045cd802518fa00b401a802f0a9a3232000c001192231b40198c570062313401f8217191a1684017802518fa329c0148ab7178a32045f48139015e0df416580690ede379a000cc8d0066315c2d08c6d005e009463e857b0b7e3cfc3b68be91a9a018c02e8bc5027202bc6ca80011c4e02aa019cc6d005e009463e8067006616640228c91034a313414686ac808b3234017802518fa15343b68d4d1d1a2f140228f07189901161468210806b396c6464033805e009463e8c8d0af63a242df402f806600bc5cd403380a63232017cc8d006a00cc648802f18ae019c0228c9304ba323453c858f007e288463682410d5a0a042db8c7b19020b2424f89fb05f62fa2017c02f191901166368c8d050609ac1408b9b18ae39c463d4033991a31b4141826b04ee0a045cd8c57189a31ec2138c95191a009463e8e711926166c0194035989a09dc636402f84d631b2014cc8d0b42009463e857b1bda1dac65388531789009e07d8838804b32340138c81005e313401287450ee615f42cf85ba804b00d40178c4d004a2e6c2348c8708d632240138c810b3e00a464f849b183a2fa40ea8139008900d60178c4d004a2e6c2348c8708d632240138c810b3e00a401a876b1b32327c24d8c1d17d2020c62b82190efe011663687b1178900d612e802f189a15f40138ded190100be0128b9b005200bc64a84cd023223d41ab8efd1a12029c0bf402f804e32042cf8025173611ac644802f183a327c3a287731cc500be0128b9b08d2321c0138c8100ca00bc62b828d0d5a16c416b402f804a2e6c014814f039600d464a857900ca009c64086a904ba09bc0178c7a806b13343734027804a117c5cd4025991a00a40138c57009a32042cf8025023232540228467191200d4626827d05ce38ec0e081b70ed631ec60e8d9900e21b8c6d64035805201142338c89004e315c0268c810b3e165401a804900e231ec17f8c1c808b00940138c57009a01e40148c8708ee01542648ef5189900960138c57009a))) (q (q (ReplayFast.packedGroup 6 0x17a405f84a50f5a1e3c2038d9b058a187414e899702ce05dc3ee40bf8bca24d47308073016224941c7831d08361ca43c786f5126a24e41ea882d1b3602fc162861f0c421c7c060807901eb10f428b826a818301cc1d7838f063a106c39686cb0e521c34791813101ea030415a86ab02b20cea1e5c79512690bc64568429125e0f5444a82ff122e0fbc0588925071e0c5c20987270df20d0407d83cb0d1a1a3c49e81a50dc21b142f2863308ba0bc43fe8903053a23b41f385df1a790f2e48b82ff01f60f5444a83ef016224941c7831708261c9c3cb84c1127a0f2c481845f08b90b163c782c51b350de61fa83788913233c6324467835a37ea22fc5e50dc1117618b83ef053e26243c5445782fe25f221ac32710a910a61a084eb11590f2e68489348787192464b434185fe0d0444a892f118e0f0c1e58917016224941f8842908572c242a344298d1a0afe15f8544879722540588925071e0f5446383c987e212821e1c92f07aa24f4347850886c703dc18b836286830d0424588ac86830bfc48b8341127a0f0c19189028787245c17f8311186e231a1a0c8c707f602c449283d9068227621cbc69f1ea90d5e31983ca86831b5c38a8895034e2aec1c2832705b60dd46148247074223b2129cf9704a601c473f42db8daa1b5c350871505b50cfe0d38c1285ff37c443742e18226182a15fc63303533acc6c3415182a206a215bc355019e06ca0d4c0710351099e0be83088473178430542318bc2360a10cc3cf03ff0a9420485f50a8a34fc10e86190b6a05fc69041fb9e2631020f6c1671a5d06467d78938831708e4563418584563dda0bcc69f0e39047634f865e81cb0e7c40e40b98c8618f405640739be220a46f887cf00e602e43da8fa1104502e66f887cf00e603943ed80b90a0204743df81f1076a0ecc7d7870110463b0c06780df03660d5a08ecdf1016220440bc87cf00e63a0440d811d09520f220bccdf10f9e01cc07287db1d02206c1c783d91a2a099c30e8327072e0fb415b411d9be220bc058881101ca1f6c08e868f106a0fb41e1411d9be202c4408838f07b20f240398df10f9e02e42808b051a5e10f44cb8a0d0ffe14ac247861d017a0c742ea82311b3503966f8882300e637c43e780e51f421ed2072cdf10f9e03940fd87be81cb37c403987cf160a1ffc058881101ca206c1f08179023a07d20bcc3f703fd04760398df10f9e02e428084a5087a34bc23c82e108dd03961c787f880e737c43e780b9085210ac0b687bf00e6047407288351d2e1f6c0bc87b501f22f8421e83c882f337c43e780d9104504760f68225032201bc0318c17036e2e4a072cdf101ca1f6c03983c91be21f3c21480d90f6a03e421e8be081cb37c43e7807302f220440b687bf0172140407282ff105d03960f68177030a08940c8806f052501ce6f887cf00e6352c40d40739be21f3c0bb816700e60fcc1f883ef106a1f6c10c880880e737c43e78179102205dc0b3815710460d043ed811d101201cc417826701ca1ed44f787290e1a0afc19f40739be2208c3e7816d0f7e05e4408838f01721404214842b087a062c6d2847b08fa06d4074807308ae33ec61e864f09ba34020c5c4a91b1101ce6f887cf01721404074807300ca11d208ecdf10f9e05dc0b38429085606b46fd80e9087a117441a818b086a28243da807317662ff408e8bd088bb37c43e7816d0f7e05dc0b381ad080e37ec106882f02f20bfc408420d8a7e057410643419be21f3c0b687bf104605e4408838f07b2055c22e868d0d1e20d4338845f1012361436a86d30e1a1c9c1a08413043e0c5c18787b50b0a1ffa22fcdf11f56151429e86330fda20ba22ecdf10f9e05b43df8179102238cc2a342679be21a34347826710690f0e349842b0d8a18cc0c6875106f10cf621e826a81bf033c06f8022866f07c41d98fc8855f06840ae80e9066d09de349865e84cb12cc0a4421783e23ebc1da83b301a2031c22f41fb895209da0e2cfa101b23b0c0af8264816714fc4da84b703ca071468a8d0709a207bc31583b3077611142628209016605720e2c53f096e059c0bb8185129e057401184550525061629f84b703ca081c68b877b02ba0f0c72240e58a7e0dac103849f0ef502e62448467030a37c441780b901ca3d3c3df8df1070a2044548882881cb37c441780b9103603943ed838110220e2424a87be81cb37c441780b901ca1c9c3478df10ade20244118df10f2a1ffc3d387b508ba0e243df40e58d1e039205ccdf1038a1f6c0fd881b055e1a3c3fa83d50e4e350441186d3017203c42f28df101f236143da8809095e03646fd83070286019c0748ae683f737c410b81fb0f7d085e7408df1038a1f6c0ab882902f21d6440841c59be214fc0e2881b042e20a20e2c3f3067a055c29f8df10d1e0f5420b87270e561e5c368882902da1efc0e281870a1a3cbc702433d9be220a429f8df1067a085c40d433d9be20fcc68a8a910c3a204434783d5082e0c9c15bc72907921a84386878f160a0cf433982b70ffd127e063815c8913119c0c28df10912127c41787af1035127e6f8849f105e1ed425683c888bb37c422e44ad895a0ecc61744ad8d260c2a251c6410b0d127e1ea8df1104620bc058853d1022127c3ed83f10d263eac404838109430c5c4d8449f8c8214f433481e51be2279c41484b71016) (ReplayFast.packedGroup 6 0xc9c1eb87290dee1c34735460d89662812211c4030d3e108c1db860c8def1c9c394871b0f1e37a22acc4af1e2d08f611e85590ddb3e0c30146eb99463abc7638caa8dd3064c5f78a868baf175c10342c5858a1ca20aac3b502a91b9e17c8dc68d8f22d436388bc8133026404680228037212c00d8bff036e2e122d6c5ad01591b967e589a706d50db61ff829f0bd603f4350836d05e9005e1c6801685670f5c38682b30d411b8e18c830f11ad1b7619388de8da3246412388f08d9f3d043cf46c7844222c2361c3890d7d18b63168d848d770a943a083e7093e035c0fa86bb02be16d235fc3f30e611af61c388b08d7702840a0416182c205bc01142158702249a109c213042a1c6a00ac29f061e17ac00a436d86da311a31fc5f50a8a18fc1a346b5834e30e2243c53f090d1ace07881468d470c7c35146b1870e21e230bc61713451aae3fe87270d551abe2ef860a8d570fbc18986a28d532e0423c46a3870e104a342c3e51d4e0594341c1cf03e519e66f8888e837f372c10e8f03037d19de34985888ce303f436d82c08c530fbc1c083270bae18a2328c9df1ee119261ec805485d30ba4176c71705d919167ee86cc8c870aac011463d871e0f44209462d9a2618a61e983ef101d135619384d48c4706ec0fa4437836a10da30fcea701fe186625981468c2f1b6c3d08a88875b145c1d645338be202b2214c693085219e2271c6930dde28621bcc18d06f107fe0ff853289ab0fd4271423787c60a9426a823686bb0f141db835c8c273f8415644e38716138a306c109072a1fa22fdc3b707290b5616a817c8bc71c9c3698a8c8ba70e8428886668b9f17942f7867f036a3ada0a1c0a50285171625980c48b7f17cc5d345bd896616de2f9860882ef05dc0b385b58206041c01145b3814a0a622d8c145028e00ec07642ed87ea091c176401581fa00522d5cd51077e3ce42d545af861a3b122d5cdc907c2035c27f8f1b1e690ba61c582e88b4b0c3469145618bca124a27ac37d0c090a1614284f48aab195c2aa446587ce119211fc561047d12fe1cd84be856b1a7415a40e58d2603921fcc3f90b4911ae349846a8273018c09c45a7851e27ea12bc11b04ad0eae1c08ebe85830f4c1d541fd87e207f20e5c1cb058116960c688128b2b101c3ee45939aa611da13bc6930c9a11ac2f682768b1312cc305448782ba0822103c3d30fcd05d629f848702ea0344063836b02ba081a0bac53f090e05d42c3c36b0ef5160e3e0820882eb0f940ba81f4897b12f431680ac89ef04a45c841d3980631740e98c6488eb1f2423a43b98ca6197427d432f865e053203fc07f09ee0ee22c0c51119d908367cb820c8af700fc01e859315550106020844c841b174c10644cd9dda1332141c28304d2332a268c615054a0a2c126878312fa12ec5de817e889311242684235880a08d2024c2a5049a012425d8bbd0ca1095e03f825709ef17544d2420d965e0832232cdcf09750a1672684f684f711945bc407788aa01da137c2951e2a358203dc22f0529017602e807b04de09ec650426d84da0a145d88271199109d607d827480f701ec65d457580da018c14c41bf854a0f7c7ac8d46835706ac5c18b91037e2e5a2b9ceff164915be7808eed0cc511fe304802d0bf10d2e699834a85530aa4011847f0aa9157e05c86648aab008c25d80ba8a930e9474a4277836a09da2a3c46f008211da13bc50d0c8209da177cb3305dd14662868ecb0a1a190c28c42d181c2387416841e983d22a8a299c669054a1f32297c5cf016e1202296c5fb13cd14ae25d82d281671444059452588fa03a21b0c9c108e90a16142826c86b30d8432783588a3312dc0da80b90892133a289c2a507ce34b2280c3d10c19137e0ce84de8977033425d44fd809205f2274c3bf1aea195a273c53f080e345c104819f035913962898b1689c7091c1ba44e18bea2a2a26fc197004511c622a847089bb065c0af81dc8993144c26444cd8cae0f3a264c023013a3e9a12dc0cd04b5131e28a849f1f96066c61984f900de008c057825a898b029c0f044bf87ce15d20c0c013000e060211fc1830be208fa0a8c151060512ee06e802283db12ec0f6448f8c2e054c26144298f8a17d42048693139e1a1431d817e87870e9469986670786199210cc24d011e3a0a04dc3a5013502fe6f88429115a064417f80bf125e0c7448140bf891e079405f82ff054a0f9c49783d5118e0fc4058892513aa1b4c3938381082e1a34347893d0cd2102410c44b58a3637da256c17f0c0502fe456819105fe02fc18e892e817f02fc24789030943101c15283e7093e00dc1aa81ad0366295c68b448f83220bfc4978317122d0ade1238d1a832337c417f848f0322231c058892507e20f5474d89d48323064405f8939115a07c47d783b50e0224d476182b68323064417f88c7186e245a0c8c48f017e245c0c88c45127906462058541115a2b7c0c8449f87ce3c2a1d7c74d075d12561d184fc891f02fc7a7892e88bf0f841d18db688533d3c05f4285850a2e82039c0730aa90f2e03986ae800b01cc00243af80e61c7a1a0c0730ec90bc603986a2856b147433341319b5e19f2060c18917a502fe6f882ff068210a444a82f1115a24bc05f868d0d1e159c49e40bf816224941c783d512720f2c481831d083624d439486ef127a0fcc6a085e50bce)) (q (ReplayFast.packedGroup 6 0x534160868f006e128421488c9042a0c9c4cd80830c660c7c26583a513d5053616080570d1e1a3401b887108521bbc1af82190a8a2174423852310a218cc0c986cd0e261c341eb861d096a21b202bc2c107b200dc02b82d302aa1e541f6814d116a0e0418e82d10d7e231430e88c902da146c269852306bd05360a682c085a70b4c0a682df126e23f418e835485bf1bbc46142d38942230c0a6c3d90299015e1608037064e0e04169885d10d6055442381931da621c434982190a8a2144319831900ad0b4e01b84a10852211c769887085a30f6437b8414858324ac034892c84eb1a4c10c40b7874a199a02bc6450b5500de01b8d29016e015c2c8890880af015c6948037016e241c34a890d08ce021c45b40b79e9e015c04380b71a5200dc13a8d090f2622ea13ac275016e015c694803705821a3c2ce8fc711650b06694851f106e246a13ac0b71a5200dc3c98844816f015c34a8d29006e247c04380570d2a00dc694886706c622fa02bc03700ae242c058886280af3d3c6948057006e219448e80b7124e1a3c13a8fc711f109d66848920816f02dc4904057806e015c058884703322174434867113450666684886a80af219445e891d07ea064c07b831704021b6436986db0dfe1c9c1e083d505820ec447c829d1392248201bc057010e09d443182d1121e00dc48c868f06aa0c7447b8d5d122900de13a833100ae3a5c2a0840b006e24547d7847b05bd00de70b81950332102c2a0866907ce127c01b84e909760b4a168c49500ad09d602b827505a20c5c21e848706ce11f449d4487862e24dc23ec68f06a911c63478936887b015c26b81e50cd202dc70b8e970a82102c37081a5032a2b7c297855b1f5e130c29a42d184ea0f6402b82d110e21a3c398885d1aba21b2168c0b710d509d602b849510d20b4449886391aee23ec188829f04e90b4624a80b71255015e6f8805705a20f8e03488c285a3231402bcdf1087a0f8c168886300ae2464233c68f1449015e28d840f0d261fb4041863300ae0d0a21ec73305a10f8e6f8891505a20d8c6f8886c80ab0f6402a42d19be23d3c4608869121e0fec07b83d905a223ec14f805580aa1b5454342d19aba24b206dc4af01b617842a9814505a20404243423787660822014c2a507c608dc01482cc855f14fc1578dd48667042c6fd41ed95ce0ccc531409981b212ac397847d15ce142c21e81ed013211c407442d388ce0b4a0dfc2a5037d146608984a90a3103d61c0873a80d312a407a843d0a2e07b4237806901be36242928a0c8c7f0e145f9403783ce0f9c6ba849f006e1332309cf4f09c50bb6176843488eb18ec30185230c7e19543094219874a1c2421485f70432355c29080a708e910d61c18434803b0f441c6801c8e770f446f747399bea3ca40f747218a5e14d2224c44909a61894390473789be3e6c011470f87b21bce1868221053e0fd419383830de619bc3874735888627fa399c9a303260f440418381064e0b6a0a0c33102811ba62f8860885cf12ac17344239bba108a306c69304710ebe34986af0349077e31083ae82332d3c051860d0232077a2c2c0f1052d099632d80d704c9125e2f08585092e036c760447b838a11ea2eec3f70dd1157e12e855e8b570f4439a41c3936a070a2acc5dd1b05125e24b8558865f1a7c2d5423f8aae08fa17ec3c5065d012617e804885b70fd416d44d187ce134223ac4750535143e7db82251e3d0f5e1eb82210e650b5e0b6850f10c207bc02380c709be0b5a39ac3ed1a9d1cce1c18e6a8bb30284771414d87020532296c6d30e4e140228cc5f50c0d11ee7d7815515bd119e29686c48337066c0f384b70a7e14642ec847b0ecd0d76193838116dd0cf628d80a306790d561e8835c816f071405b81559d8605540ca84670365055620383550412057c01b852302a9186641e8d0b0a01025608480950c311cc6187835d87021afa065c35d019512062408534811302ec044810701aa3dcc011435f8d263eaa133c4af14b507f62fa86930925077e25981de829b064c0fe40958fd206640ca8109080e0254050814c81972d041818267051a189c1af40bb8556040c23e80cb01751cbe2558d8885f30be439e41c391fe070a395c48d02891c860be860885ab101c1ca8204850726041418ecf19ed025e04b8b2a81c7101c0f382a501c60f8c16a85508e3f12a42db81131b05190e01f8f04829b190c0a6406780ce02a20a8c3c502a111661558e0a86df10141274089828e051404480d4850b354c14241df8a42028c56b866508b2077a17ac36f05e90db6260879b0f3e1e8437f86db06d91b9628886930dc91c5e0a28f4702911c2628a8fb28dcb1904235864d0bda12f432f455f84e63abc65544f58a22157a0a0c3e90281062e259818a878f38c427a418b81462b5a0b0c40b0a823a5c70b8d75020205840d981a5073e062a1a7c4af034a1a4c54c40eb873e03ac5ae851b0ec602843e9416f8a2a1b940b786e5033602540ed4233873a08cc6d142df869e374a05bce17032a3a5c1e685410cd2079c1b383c7016e14d4261855b03490b762888c6283f3062416d81f905be0b747c04239895e08e224bc4af01b6178424b85848dcf225c31c8894889f0fc4227414183ce19a420580ef0d8a3a5c3738e1681db051c0a084af01d91c1e25780d902891c061fd8f428def) (ReplayFast.packedGroup 6 0x46c16c8605092e2334352812d0066129c6418c6110863212019c74b0e9e35c43b9811d006631245e18c8b057608a2019c5bb006615e4625411d98d6398c63240418aae0e9c08e804109a619642db411d8aae158c69786310239054e0e8807102a6068c0c784b7051e3bfc2ab85a71cee151c3c2815d05a202ec226426f831e01c429e8421050a0ab41b8826e850b14f40388769050a054c0d14421831e14f403881d1084211ba25dc14706b620fa237c4531ac1063e728818e84df01c4349846f0516182452d826e88df01c412c8e7d195a3e120c7c47700e20744147818f1636169c0d387c704b21e442a8846f0c0a1cac42c41438966050a25ac8a3122a1c14489405380a620fa250c50511ad0ff60bf817086470ff4367867e85f303e43634175848e228a0a6c3e501563cac0ba81e7029a19a470b8e9708161284370800b19720be20a6c0ab1e56070c19189b5029a0e2449641c387aa0f6c47d414d815605d404289351256053449b40ab816221a441d838907aa070c0558846838702c40e184ab89c621c20e1c86907da20ec1c483d50d1e1afc20a80bf0e4e14fc3cb84c110c61c9443581c3107d128670b806b1d2d127e44e83151145125645283d1114d121e54688b088fb22d418888b888f7247418e88f888eb03ec48c446788be03ec75c445f81f6243a22dc4b3014a17140a386090c160424082837d04dd115645a84eb03e110f636a86d70e2a0dd479886a0885b0fdc38d829d1a19108615683a50a2a19042b943fb87aa0c3c78843eb8cb2134a1e6c5c910b217e21e0c90b062e24721d8c92b062e244a1a1c34310d2218c189885086470c8c43942c587de0a7c1628206818b12ac062438d91160e3444043ab921e22e41d4c3d50ad90e0e358838311110dae1f6890f07f623021a6c3ed0d450c8e042867884db0fcc328426383f208fa09ec13d1d2d05a627c836a8023004429d826302d2161a11fc189075507c66f888a080bb09b4757805c80a70f84029883b03e221b2029c0530d3610141f084eb108e21944368385031206bc1ec823f0f5e370c0d38851064621747898221184a308c37988630a8a0d7c2fa847480a713ac42383e110ca21b40c480530d1a3cdc4318dc910a206ee26a87190db61c02029c1af09d6211c1f0839b017e143434f8dc91e6e21445678863022a03f402940b583ca06ec05a834c873720ec432868b10e10da645e80fd12150d9e44380fd10e90d8e1f2843286c30b041d3433d8b1a182a19bc247121d0ca61da8a6e85bf229c34788ae85a718ec313866085a30a3c03342238afa0c3c1118032859b0fc41c481890a12361c1d48bee825b2ee46018c01180e04b460542ad8c8e2d220ecc17d055a0c22009cd29002505ae335866d015903361238193184d023e62d84f7177d00de08d8111006e0e6c25f816b017e0ca47c8849f019a12ec26f808f03b107ee29084b303f50b0615b8f4d11550ade7a6833d115109e665f8703199d07ee3c4850f0bb101be0378cbc82db01dc01b80bf10d605b44364077806e02fc28a819d02da01dc0fd416d82da2b9a0fdc09d1259067601b80bf0a2a01dc04e892a81bf00dc15b80be813b00dc05f851500ee02743498037017e02741e6811106163ec41d983eb02aa1c241bf83a505821b1c0fd409d806e02fc28a811104f23f2c19b8fc9064a0fb473a83b302aa0b340f980df1da2018c0ce806d06fe0e943198df5013a2e7426542cd822200dc05f8279056f3f241d98a371f9509e60888037017e145413c816d096e34bc1664279918a3c7413c82b6859b24ac13b88c304f2116c47e42b7951a1b4c3938565120109e678e82151b621e2c39386d30d1e078210ac68f0429033e76181db03de033c26f412b974633440958bc8843323ec76d891c82ab10840aa41e186ee23220aac86910ba0c3c43141119e9e004a048c3e70cae12ec1664013806e02fc00984a1054a127c1f3851502aa06c469082cf019a07841d280910e6e0444216409188aa02441b041e1806e02fc26e84c882ab00dc05f83e7010e057c0f984e50975021e1f38d0680270f9c0f88037017e055431986410026021c7e483eb03c20dfc1d2886d0686086404e825b8d1e24ea10cc343121e24c415b88e083c300dc05f8155002606c47e483bf1f9639d41f385151da214aa04ec3d5082a1c9c3cb867b1275004e01b80bf0a2a004c03bc5371f3d004e01b80bf02aa1904206849f1a120f9c0f88515022a096c26f81e1074a395400982791a0d004e01b80bf0026027403b41e1806e02fc26f811509ba0784011808f13f61f84436834304320b420aac037017e131c08a8037017e127c12d84df0a2a3f041f38d0709ca05520cec19d00de30ca168c90f1182238407b8afc84332b2c10c8c1b05832a3436983d5138909e61f381e502d2057c0aa85310999086620d85e3118505560b4815f0aa9053634786be806f34a41b4803680af0fb41684037806e015c22f891d029a1a340aa868f124d055648e886508521bbc10c88f9117a1f8469885d0829b015c01b8155117a21940a6831f144a237c13a892682ab0554490414d87da22f44d186d30e4e1d6a02bc03708be00dc16080570d1a1a3c0a682d304f20b7c4648155126d0b7e37785450bee18ec28c88c284f309e410c85450fc218cc773427984f22412169c0570d1a)))) (q (q (q (ReplayFast.packedGroup 6 0xbf2024c3e7009106062b381fe813b1ac41c1887a805f37c413b84a3035600bc320800100a61b9429e846b0d260d7c1858115147a0ecc04e81811abe35841b98bd2813b341c455402f83c206ac02986e50a7a1ebc3208515013a1a4c1af81d9022a28f401787090cbe2f9c5ed889d04e214a42138b7c835713840d541cd87aa15b446240e38712038a00bc88b110a005c44041ab8356073413b85150dca1904349823903b21934185865f07660efc051837b0bbe17f435441cd839a128c13b88c4839b07340d581e10dca078c34682390cf204b449041e3894606ac0f083d515961a4c11c8679071225da0f0c7af03c106ae3d781ab03c309dc49641ab89461b940e681ab03c223e445a812d110907860d581cd053e0c3c25186e50d2609dc32685e503c6078445e836904c1078e21c887483c30c3c11f88c4835706ac0ecc3a50d261c220e6c277122906ae0d584b503b21ebc25181ab06d6145456786e50c820734346864d0bca199432f80a3100a234c36e88b111a203f41fd41cd8dca07640d181ab0a2a2b3c0f181e111be091c0e641e18f5e1b943f081e083c7240416b81f083c30b142ea869304ee182c257893283b31ebc0d58515159e1b94470890f11f6247419b81c3061a1bcc0e6c693198906ae25186e50f5e0e9c0d586e508d609542af41ab91be220447088b111ae08fc0d1c6e311ee0c4c46841a18756221a0ccc2a507be10041e7412b91460c4c45341098256042442f4045808a08945c3418f92560c7447e417b8b6a0c1a0b5c1e3035619e20aec1a7157630c20a9cabb185904a67288e430605048665e8604821304bc0948bce81db01041c6888c81c70e0444540cb914e350445740958846042414b809501c6150c08487e91972002c06581090fd2150c30f8094819703b407f80ca812b02543f481870a86042474b8f330242222c4468897112a1a3c1ae41219e66150c0848e9702422474497893102a20c9c1c2868d0ac23712090cf3302123a5c090868f05be1c1c49b41219e6604243f481870a863a5c0908707126e042479985430e0e24d4345892082a32474497868b1261048645288a7115e0d7445640cb8212101c090839d0b7e2d040ec8627019504863f485431e6612cc2038109012a05442fd80e30212051c21280650d0a04242038395076e025400581511972038c68b80ed0a4603fc25981450b62054c346812103e1054e2c4871f0422189c1ac861a8243042404a800b1972038c07684b3028a02f407f8407072a0edc14e8151038625bc45383ed113a0c6420a87290dea0b1c16185d5043e1fdc2c440e98162014e41f8053136a21b2029c0e900a621a43478871107e05b409088470d1a20ec432812d057e218a096c32707e20e3c1e88262824303a40298869107e05b434784aa81d303a40cc883e81d320fc029812d02da03a41cd82fe81d321b40298869025a21c41f9812110ca20fc0b6883b071e0f4425b8153030e105c393886b0da6071c42381a1033e0ccc01180e908963f420a9c83f00a621a4096887107e621940b6883b071e0f4420b87270f2e3dc43198e3700a621a4096887110ca20fc0b6883b07a21424423412d8242014c4348865107e05b441d838f07a204b4423841f162602fc39387110a7a014c41f816d107621941ab85ca825b1bbc090c85d10c604b4029886910ca20fc0b6883b071e081c393879709820484438412d80a621a41f78865107e05b441d838f07a225dc4234121907e014c0b684e2823b0f9431140d5873a30a2067ce4702f503262ed85ed0c0d03161d38b90810f085c15b404180820e4c1c8891c808323841c788de806701041c783d100660fc40fb811b018a1a3c043863d089e1c9c05f86d309c20782062c04107e210aa043c04100661a3415f868f0d1a0c746d88231126d010601980b107e2103c54686d30e4e0f54020856d08f61a3c2148926806707dc207811b0162045407c803307822f72020c3d5131d00ce1f88033081e046c0aa8317114634244894033961218f2009cf2b002500c602083a5006200cc0208149031e065c03881471c6203540648fbd1dfd00c60c7804100620474043818f008200cc41f80c5109a137c05784ba810f01040e68033031e033c1d28eff010e216208ec04100e20e9412c8604818b07a441f40318a6e3af41d28030808300cc0c78071023a358423c804102d6163421f8443088e10bc06284e7034636845d28121057a216a062c03308f20474020816b088e063c0388d6109ce00cc23c811d008205ac21f84470b1a0eec0388d5f03460064683842f11e501066f8803308ee04b40c784ed09e211e4038811d1ac201042208483018a067c0ae81ad08b1031603886ad1abe068c0f780c51b42048441f412d83ce37f43644041806601c40a98041045237f40d18019025908a641f8033031e04740388d6109ce07a60f5884c8083054c019818f08f201c408e86ad1ac209bc02084e7088a07ac426886c80830a2c03882451abe068c6d0867903d23cd4090886910e2010442341e9974a0f9c23288cd12f9054e0c7803308ee13c408e80711ac20b8c0d18149028e38c40f484850c0904b641f80e7109904760198453031d010634782cc8067063c03881d11cda0a3c2d382591dfe16642ab8153006214fc4488dfd1abe1e14020875d089a00cc32c85bc8067) (ReplayFast.packedGroup 6 0xf8427584010a0a0a9410e84d11a8e18046fc404f80a6009433c8385064e0f6407480af03120ddc1fb81e10daa1b5c38687151cd6013c1ba824504be128446840a9815212c425980e909522482054c61d00d6023c27584b10966002c2548053004a19e405480bf01c20374137869f0759037630e869f01b9038602980250cf20e1419380e9015e03e441281a90bba18cc122869f009e13cc48285050da102be029809d015e10040df40dd870a0c9c41281a90c6613cc4c5865e815312a425984b100a6009433c861d00d6023c275800b01521a7c28886030cbe18cc0d881a9015f22c418d845481531874047869f0ba5023e25884a9125501ae25884a91151002e25884a90966014c035808f1bba002a04ec8b9062a22c2047c8e5062a244a035c00b0bfe12cc258817300d501b66a383e1085e0a9406e8199059e09040d5855b1ded01ae0298f551b9204a2033c4eb03ee228c1888454809f0c6c4724045806622e201dc5ff0bfa1b143b481a5045e3a54327829508d2165a005c4b3096212a4005803a80530b0c281400b896612c4254802900a6009433c800b070a0f642f285f5008a24ac01988c918363502022c5f5096612c4254802900a6009433c800b064e0e142f28045017e371449b4045880e001c29f84e71a2e027c7188295045a063a021c3e7115100ee1d880528017002c0294029896212cc074400b8bca0f0448e85f507120f541388926801300242588007813a00a40a7896f02360d0c0038d8b1722002c036806b021a314c60a826911020624458400b8052053c4b7811b000e362c04780af17221adc00484a90cf2039c03e846511d5001e08d80290d6e0ac40a7896f0012001c01d800b011e11a477d8c7918e2250c621400b92de04e4070804302d619e4455857f0a16002a01dc00702360f9c06e8d69011d00a604e811b06861adc152814f12de002416c811b05aa2f7c091811f17222efc231846d1a8a00ec6b38c7318f231dc60a8067009e167c26d8c5308a238546084009829e37c44b78009013a2f7c0938c74801337c404e814f001204e46f8896f008900260a78df112de1adc08d83430012362c04e8108801325bc08d8009000e3c0c01483a71ccd01160228c74813b046c0128206808b0114252884c808b04bc022802512de2e42022c09d02aa011204ec12f172214740ca4045808a19e40128521094a076c3bc869d056a1994357802d0451011609384a5023606bc1358195013a147402281db0af602a46c5806517a606e45f241db8236076c424404584d6065428e812f094a0d6c426804502d509ae13581af094a399c093813917bd09ae0978b90840f03a41d3409d813a08161c4809d07160e1446d41db8d3a14e428e8779056a16dc2b885ef1cb234cc25e81b51dad0656012896e82ab1a74135848d0ae1053e6f88024825307c418d889c804b3d3c012811b01d201dc54f8206804b046c0748077114e046c09480bf004a03a403b8521063e06540aa814f0c3222ba0aac68f02a9065608d80e904ea10a435b41558d1a306c6048927074a2a5c3f641298a4200bc103831d063e04a40aa868d181236c405b83a50c56189413b817082ab046c0748077004a053c2968216829f046c07488a48253046c07480771155042e1be8294807f00ec01f8328804b37c47a7810b023600940aa8343006e0c5c453410b804a046c0aa8343006e228a012cdf10049026e30c88a4804b046c20383250a423d3c37780bf004a1adc152809b05aa043408581d106fe3d3c35b811b01d201dc24a8129030e053c73e800103b60c7c604819483b718e449841958dba2dbc478414f9a7e12e42f288e111e2132c6a0412983a2076c0a782c481370c947a780250d6e046c07480bf0a420c9420382a502521bbc7a787e105aa31cc63b810b09b6136460a8001036639f469f85f31cb217fc2e64025823603a47a780770dde1484192840703ce0e9404d8d17040a16fc2938187032a396434682c707d211ec2b783cf055606cc01282450fae229a163cd590bfe029c1ad409b874a148408582c7013606cc26242c79e9e046c0748077064a02fc377852107d20f0c23d82c7000218e445742c7874a192c19a84c502160e9420381e703663bbc17b8024858b0e8c1cf8077058a0e8c496869d0a3e152c258892c858b0c7c44d42c38e9a3a4215fce0908a10af604a891285773f1c45742b7975630e2156c6670cca08a430442859b0e09ba13bc1b10cc909c63478d4084df37c446242558f2e0952131c5eb0c720c8a130c3db03e1095626088ae847f238444088ed089e22c211cc8b9089e245a118ce5d127508a630885ac844b385c07786c51d2e07a43904211979a2eec26d8bca83a30744051805283a30e8c08d81d1040f02c403b88a683a3074402980b103f1074611281d11c2e0844029820706fe15ac39386f900a602c418f88a5115e186405f832502ea1a1c45142258422014c103837f0ad61c9c3698217951a2262108c68f04220e7c0fc88ae8423081c0e88e1704220e7c0fc421187aa014c1a68727005e1b4c05f89a31131081e1cf83a311c2028c0fc889c83ff1a4c17041299ad604a20afc69305a501561fb80548023057c008419d823606720fcc40f02d90076189801c80ef046c03b41e989de123a0f1c5f30b9d07861fa81f883b3097437541ab877a)) (q (ReplayFast.packedGroup 6 0xd9c02a404f910e0c3c1ed829f10ea00bc44a81a715760d9c380836517aa03547cb80cd1101010e442867904ce102443a805300861a5c2fb824f0bea372444580f9068e0a7402a404380a600bc44a8875111a03a418e8083111500ee00e8037085219e4017889510ea221c01d83b3077e1014446873311163d14074403b8cf2183444380530d26045401d8d35110232a4125403b90ea014c07b8345111900de00e8679069e138a00ecdf1112d002e1d98e2c800f0e9c62d40058952007433c84b1096603a4029800b04ae001400384a50d3e01ac2758043007600dc0248c4105f21b1c09a83f7031236fa024cf831e5a3abc5d440438cf2014c51e811517f6239403e8b7f08d211b42318d4513f62fd45fc8bf717aa2fb43c084db0b3e018415f403b89d6023c2fe806c806f01f4472401d9e9e002e25984b10952001c002806b1256079402984a501d201dc33c8041001600dc1f382a5007606040218407074e0fb466c801d18121cb403e86cb026a2e8c0788b628087014c6378033183500ee252868d0bfe180420d8d210e4e1cb405e86d30d9604cc09b80f100fa153c2434037896212a42598053000e0014035892b01d201dc33c804100160124021872d006e00ea021cebb008500de25984b10952001c002806b1256014c07480770016012475d86790082129434685ff08361ca439686f1006e239449b840700fa3c8c07883070612091414e82870512083c2be83f31a82179c13685e90b761db41a0860f0d41012607486790d2617d475d80410dda3ec42b38c41017e113c363404388260fcc49b403b81d219e402080530de223941d3803b00fa248449b82210d1e0a1c122805c80773aec6d88901120a145c54b826c806f19e402980278066230a005c4a900d612cc258805301d201dc33c8007000a24ac25288e51226002c03e80fb086100761ea84128017248400e8912800b12c425488a9096212cc07484b10952377449584a9096212cc0298ddd0052001c0028471005e02fc33c800b15760cfa005c037001500161ea84b30962014c2548ddd005219e40198007118600ec49b8921095212c42598053000a37740148679071e001c01386c3017e1444021861d0cbe18cc136404380ae23f201dc02f001602fc01bc63306722482014c0b10339009e25984b101d212cc25880530d1a12a46ee892b0d2624dc1f986010bfe0974003807707aa19e420c872712420e3c1f9868d0d8602fc28880270ca619640148ce519de33c467a8cf30426140c2e385a30c6a077a014c54d19f21db43b88d6d0a0633ac6738ce90c6a15dc10985c70681009e66a802919a500166ee80048033153434887230ee1001600282b104ba001c6378c650bfe18046348c670b3615dc2e0876d0eee200a005c6c50bfe279a002c4a9096612c43468019000a002c01380e9006d009e0138513115100de01b84b109660064254807f0d1a002c1528005000e368401d8c211d063c0417d8a55079d00ee33c8d8f171e304c55d81b705b900de005800500321a3400384b3096212a4053809f00c619e401c80271b761e0c1488c5a804f0a9420381ad0c2a2ef4256817f09f9002e25884a90016009c495400b896612c4003800b0d1a00ec0774027896212a42384005803212c400384b300a612a402180370cf2001401380490016013c14a876908e224aa027c0190086001425984b1000e12a402980370cf2009c0558049001608bc0d2821f024a2f741be845f18ce1a3c33787fb124d012612e800705b201246328b8f18a2284c2a640498a260a94158825d000e12a4145824d188202444be85df1b9e2e04027402780a600dc05580390d1a0a6414d8027054e0df430185ef009100e607183851239009e029800b0ed2009c22f863f1239009e071868f08ea2fca002c4b30962014c0038043006e02ac2348463000a024c04f846d00321a3412e8d330cca199c013822f051a0d2c01c800b034a0164301837d04ee07d405f80ff0422016c2a6876d1a9a3a345fa84671999016e66a846717f501661148e0f0552067c14940398d3205c2013c7610b7e115a002c093013e00dc158825d05a20a446208091041e052c0138cc317f6337c66e8059044e00e436f8005022e03cc41c40278a9a1db43b58d71022e089c5fa8cdb004e3302027cc6518ba0ae42a640438962001c259804f014e02ac021404f8962001c25980530952016c33c80ab009d016e25880070966014c058805b00162f7422f8e97042a35e202dc68d0b7e14841d28d3305020ff2027cb8f024a033c60188ab037a145c02f404384ba029c234846d08c6027c62e8c6318be31945ee805b0f32167c3b58e5f1b32300c2288df309b6304a00cc4a90962010a005ca4300a5001e25884a90966014c027840f076212cc2588053009e103c00383d501d20094071806b001612a433c8921031e0a942898429006624dc461868f0c3216541368933017e006431982ae809f12c425980e90952013c490408f89d6100405781be809f01ac04784eb0962002c25484b300a6009433c83d9064e0e1402780a90802230c0c4837707ee10f2054c0250cf211f40f08912809f12cc25884a9001601ac04784eb0152013c25984a90962014c0128679070a1a7c25884b300a601ac275800b015e28f408a80250c06177c2ed83a109ea2aec0d38bd6815f) (ReplayFast.packedGroup 6 0xf66f8807f00a60014542884d1b1600f40f7407f8cf213ac04a807f1e56010403781a3000d01fe29d81f303de1dec1d98101001e00f47b5407d827204fc1058e7b0396341a032c13b0641018e031806503aa359c0f740638a7639ec1048063076635a203dc4eb029901ce6e7868280df13ac47d88e1012a243c186806f1a520532037c8e111f6243c18682190e723102036cf2b1a520442035c60900de11ca028c0510101017e1ea868f0ab9016e2ab873480ab073c08e40498346243c47d830d11c1010e02488a700aa0f5402d8899008615b416088728087015402181f100920b7c30688a880b7010c0f8804900b60b7c03583ae80b7016c4578055012a228c2f58049114e13043d186b900be2274039806d008607c403d88a51156021c439868b115a036c454407b866208ac1ce86891b460a6c3a4859919fa088c658407380aa010c0f88049114e0e241c08873030a2292036c055012a228c02d88af09821e8c35c805f113a012445383ef07aa010c0f885ab082a22941c4822b1eee21ca02fc8a30092229c1ea83870256367202dc055012a010c0f88693075e06943b4813d00f60a0c44e40558092015416f8053115e02c424a88a5008607c445387b71146026c1c08501115a09b406587270c6617943698217080e14fc4558d3f0a1a091470281870fad0156024805301621254452804303e2229c1c080550d1a10a445183c9062e226407a87690d8a138c0d287270c66152438884351139015602d80551145016e02488a700a60b6405888a50a021c9c37c86d301f6085c205854100be227402d8e17145e00bc65c405f8092229c029831705b202c424a86ab02ea0bba02dc2d900a6012445380b1114a140439386d3042e1da402181f10a92069202ac043085207c2021c8ab00da0124453805f005e0b7c02d889907a622bc284887300860154029406d8092229c02f802f05be016c44c83d3115e1424439804300a60fb44528327070222ac03685d7114501b645484b70a2a12bc0448163032e11241f581dc80bf016c44c8049114e22b402f869300da22941938381133618a43198545114501b602d8899115a064c02488a707a601b443981a70712113c60a8319073a2272036c05f0d26010c033c05300c3124c14b806f0315017e02d8899115a010c0298049114e0f4c16f88af0ada20f443987a10db61614543405b8086014c02488a7012a228c14f830f00b60e241c3838110e62274452816108c205bc457824504c622b202dc049114e010c029809511460c3c1f683d300b610544548727069e095202dc0490086014c04a88a305621a3416f80ef0d8a00bc0d285e50be218cc456805b114a05841198873113a0634174405b80920502021c049114e0fb418e80b1114a03d439386d30df2010c34682df005e22b44d1889901de159c2f289b91145010e02488a7063a02c445280f50e4e1b4c10b80b1114a0124453831d0702015c30e88ab1152016c37786e111461794021405b914a0124453831d00b6017c45188ad080e14fc0cd850d096e160a02fc049114e0b7c1aa88ae80b7012416f82ba80ab0ac4075404f87ea1e6c3ce87a10d421c5436d837505ca311a024c0551146012413f88a4809301247a788728093017c193804900a60154451809511320fdc200804f04c207c43e581af070a06240d48d87085a1b5436b86db0e161a8438a87a1053a0a8c1508375048a16a4182805b0bca22747ca83a1115e1a5c01781a71875017e193804900a60154451809511320fdc200804f04c207c43e5868d1e9221cc1c281890352361c21686330daa1b5c38585450d421c5445782a305420dd431b805b1bba227202dc385064e08841eb8249067601cc0ad8159079501560248053009e07c416c805f114a016c3468f4910e6018402a889880b7013c0f8869f1b92016c6374061864e0fd475686d51b0d017e1ee8399083a017c44c804f03e20a7c1fa8261080a22bc030868d1e9221cc6c386d50db21a8437f80fd0bd60bd46d34061880a22bc02f8899009e07c4130836c80bf0b6402781f10806343c44e82530b49013e79c8f4f10e605e444c88a5064e0f641c2805f1146013c0f0889d0742316a027c899009e06ea02fc05f085222ba02fc04900a6025444c83f71e9e21cc0278401114a0e1419383df1b0e1b5c38a8375048a12442e1404980be0e5c058869f1bb60e8c43981f1114a0e8444e812900fa08840248c4080bf017c44c806100ce1a6c38e4067816222947a78873070a017c44c840311460c9c08d88af1c021a7c44e849f02ea01f40338191041a2e7c695824a80cf37142f280050c11018602f8899114602c445281f100ce0a7c7a7887300c222bc6a488a503e2228c1fa83271d5a1bea030c3f50a821a6c35386c50bca17b407d86331bd622a437e85590e2a08d41bc88ac80bf02c445283d91e9e228c07b81f701622294193811b10e6013c1c281e11826043c5ee405d84420c340ec405580aa100c45182b10d3e093c6ee88a5113a08f42d7405591461a6c02a825101de1b1445285e50c660bb422d889c80ab228c44c80fd053e072402a88a480b70c3444e405981c600e4446404f83122262021c0fb08b900ee00e80371efa19e201bc037003a00ec4428043110e0a7c43a804f0d2e101412780591115013e446804f1116221c14f887500b3))) (q (q (ReplayFast.packedGroup 6 0xac446801d07aa10546858130805700041ce801b06fe00dc003800f00a600ac49888c1114e2474496801707b20c9c09887a1009e1b6c0d08201001703c4005884f00e500c6369879714960802015c037000e0f5420a80770e4e23243cb8130802f001c00b401b800e006c0d385110061006e000828b18820a3c1bf802b0d1a197432c847700d2394403a801b0cf2030c449401b8002003c029801b00a201dc453892d02ee0034063814280a3001c00780531182073417388c2805701c4003802b1182306c01c8c39175a06dc2c0402b80e2000412e800f031230c45c4802b0a9a18243b98e310d8201445ea407780f20ea2038c00104ba00dc007888d003a0f54347841519ee338c393857d0f2e018c33e4001806e001c4b7803500021c0c038888d10ea00741ea868f00ee1afc20a88950e4e01fc03e8797030e19f41dc849919c501c601a80010e0625bc01b800700f624c44608077031201fc3468071185630b424c849b186a1e945ea407180e20964304407f80fa01fc24c849b1f123e5203fcce3185a1974018407b806a0004381896f006e001c1ea807700f21054393879700fa01ec671865d0ca600c427d815280fb001c670865d0ca600c427d8abb185501ee00384990cfa15b4464407987aa00dc511806e80ef091466882790932126c66b87a517e501be003868f1836361c44b400192de316c1d3833114a6314461f8c6506a61684635857900de01dc32989f9000101de003800f00a6182430582c905961034180814480df01bc30584b9144230fa037c653187e00043e9835103a500d644084cb000e22c4470803511e101a62c982948073001c55d86b4806f001c01b40238532025c011400383ae16e400140278626017a003c0070a2e00e2003c00f00a6009c01c8043000a02540428007073a025c052827b133e1134239403980d200e41ce802680d3003c0298005012a00e40348d53014a11da034c039001e16cc02940339aa627ec23b40278072003c0298005006601a40a38149004e0a62034c00f00a6029401c4033801e014c0198039000a144422d80a50b8a07ac3298169028d00ce01c800f00a6001404a845b014a17140a381050066197423b81211aa6042a019c0a5000a16cc013c3c70535004e7ab860a801f010c00784eb002628f408d81151e9e377403b8027000a0d6c6a280c0804f003c6ee84eb002628f408d8115013a2f72009c48b001f003c037892a801f004c058811b008607e40038077004e046c007803307c500e600380428027004c021402780ee00cc44c4013802602c408d800f03f201dc01983e300d2046c00980b103f201e401340138162009c349893102361a34007891d07b201ec46083ff002601dc4ea86d50e1a00e40a8832703da24aa03dc0270026247403cc69300f1009e03d80270236138c03c8069816201a4452402780de01ec03b8027125501be08d806f001d01ee08d800f0a3602dc317801280d3046c0078069124101e603b80790e4e01ec03e83ed069224da03ec04309d624ac03dc07b008501e608d804309d6003c03c8069126d01e6388804300ee0fe403c407b823613ac034800e80f3046c275800f016602fa03bc679112601be034804280db06a44934023849a008a031c59b094e35942e04057805a0ab2026c319126e230c02f82bc808b373418c8c410442009201bc3f71e3a2302012c9270d1e247200bc1891181003e0748923001e00940748017125a00dc1ec805900a6209c49d868f0086001c12e8d4104da168c2f3863512661e54480831d00ae1884178876b091100de12d8501122a1c9c3cb84c1127500960748043125a014c03b826f00a600cc449400f80c601340078025000a014c33a803714b6045451e892d17ba0c5c0224025800a0134029800f004a296c52140639c3e0f84455404d800a00a633b8029009a018c349815f02321a4c37481fe80c700a4026869302be01941b7806280cb1a4c52d8609005a3aa42994063801e00bc0d38abb005225bc60a4029809a003c01787df073a0e641cf8a5b001e00a40178abb125a068c609404d805e01343498060809b19d401b88ab04860164014800f03fa24b4026890b009a22f431688f8809b2454096826e808302840e84029801e10a401e8029005e069c55d892d0086035c48a8c1306261714475403d8486010a014c2650581007e06480118a661822007c01109c6003c008801780a603a4009c0770085004674b81010d261b1470b81e901de17b42a081e70cd20d3c240400f8c260d3c34d854103ce19a41124007801e00440038009810a03a2003c011001e13ac00980ed0012342403e80068013003c0088013001213ac1d34009801e342439c84eb0022014c004801318b6310402080170431004e27581c502d90046026800f89d6003c00f80130a76037c00881ef1a0e034406381b3046d007e007806d001e13ac0148053012a01bc69488fd124218a4489400f9be2003c0748f2b00fa01ea007cdf109d6003c004803d0cf1003e33c800f003d00f60208006803f13ac1d3820518b5003e0078df100a5003e01e80d700fa003c032820a801f00f406b806300f2034403e80c7001e019473d400f9a0e003c101801e80fb025403f4063807a19e403180d7012a01f403fc1a300dd01f6275807d00fd018e33c84eb00a6018c03fc2050189) (ReplayFast.packedGroup 6 0x13fc1b08660801b1a4c357801e8013001c005800f00a6001400080290d260324357818306560042003c00b0012003400a800300160024024800f00a60014003867500521a4c01780e50c5e2aec0d3896f0076070c15b823f002e310400c8b8913f6309c19b824704710066003827d02b9005e00287d31f1e288401040158006002c0048049001e014c0028007002a006c33a8693005e0074076803b00320f5411c80170f9208ec757802180d6190a00bc3d5000e3104363844f002d007600d802f0d26003c033401b8016000200cc015001600240018005121e23ec48e85af00ba1f247c18eaf1f6a11e200ac0030016002400388e11162006426580148033000c005800f0386002402480530d2600bc030800b0006001c076823e801700f434f800f00a6002c2494017920616bc492400b802e002c00483cd001e014c1978042802f003c0298f7b0085002e0028dde8013001452d80010d3e05cc02140038006103c005800f00a607ec002800900521a4c01786e9005a06d400b8019015a006c32a805a8037003c02981fb0006103c0048693000a00b43748437005100660078053000a07ec001840f00121a4c01680290dd218ec21b40178d26019431d86608007002c0078053000a005c1ce8ddd000600a4032863b0655005e6ee800f00a607ec12e8005000e2304446891d0006016400b83d90cea1a4c0178a5b064e243c38082db007200640ae400b800a182c34f86930003003c0298001001a0084001800b001e014c00081fb18120e1c0028dcd0632316c020839f029237d4022400b801e014c00081fb001600043f08d290085002e005800f00a6000c1ea8001006e105c39386d30b0a272a005c00f0016001c001801d0d7a22c4007800d00a6000400d80218d76010a00dc007001e014c45a804d001e014c00280070292036444c400d8006003400388c91172007400388b10d7a009a006c00f00a600140018001001a1a34347891901fa07ec60486d106260e1c340839f004a1c3c6e686af0316124c2c48e0d043500360078053000a0004006800f00a6001400180010036010405089fb002a09cc3528a211bb1006e00d8005000600740108033002a11e43e98b9c802b234446b801511e100862908000803b003c02981fb0001006e000800f00a6006c0fd80488037003c0298001000a003602180d70cb60522005c05301460002001c043125a003c02980010e0a24aa000c007001224c44608001000628944974003801e014c0048043125602644964001800e00244608931001e014c34680050002182c01686090bca0294001892f0a22114c23c8477028e171423f8047067a086c46685b50172189419640038d663e2a000c043006a003c02980050d1a002449880010c16182400585570b1e162c23f800d0f4a040c0838301000609cc1d380b507ca232c02a400d828a051c06880c71636023413981c1074d002e0078053000a1824305888d002e001c460800b0e02311c48780f102fa1c1c010856880171b6c3d080050c121794544892f125a2a4428683a700ad0026002800d087600741ea800b0086006c006800507aa002402c8b1f1a81007633c800f00a6001402180d9001a39a400080071a123e843838717110a05dc015831910f900360218001000e007400684110d1e306c0378dcd112e1b5418c830f11e2246449b800f00a6001434686090be600dc0898023124e01b41938633056608c40ab82f3076a10ca011c0bb01b20d8c08e839d02ca022c011400d803a0004003801b001a21d444280150632068401a802b9126003c0298679017603640028030801b00741ea8001000e0034015804b061e0eaa025c00f00a602ec0008319006a03640028007039a00c642782ea8057001c2b688b4803b178433c8471001b0f54005c0070ada230a000c0050002003449880071182223434686090bca002c01b8d870c2e1b6c49787a10cfe18cc069400d8d1e01e41c48896800300040078053001a0f541ec81c3123a141c021400d8036002c01b8007001a2234460802b0f1a00743d086db1b0d007633e867b107a1794319892f0c0a1754339861d003a24b2015c88d002e001c460803118c10036000800f0036002c01b800700a600ac28486c30712231c0218cd1082a017c393872903421e5c3c7867d0bca12743028bf30baa15d408186730c3a0034137402b803600dc4c987270e521e5c3c7867d0cf6179431986e70c0a1754339861d1126007628686628037001c49888c90752225a005c00104ba00dc003837f0036002c3468659073a197400e83d5005623242b6889680570f5420a87290f1e1c9c3cb86d3000e003c029805f0cfa06842f283070c0a040c08385d50ce6010c015800d050a224a015c007001e2aec0d3815d185a15e4031401d806e001c498888d1182229c496801702a212dc2678d150096059c00e87a10db6071a00ec007001e014c260867d034217940bd400b80360dfc0008037001e001c029839d003a00941ec83270c12179403c8931111a230445380171b8a24bc005867f0c6600ac62386d50db21c3432486ff053a08c4286865f03c618744878e6b1bd6087c27f8dcc8057223430485e5064e24c46e2892f000e230407e890f046214340f1400b800e23044988327001e0f6402987a1009e1b6c4878201001608c200ec37f006e)) (q (ReplayFast.packedGroup 1 0x2001c69d0003001c0078053000a00040a480d70085000600480070016000c0078053000a0004014869301921abc0c1800d0c4a0bcc1e2803f0026) (ReplayFast.packedGroup 0 0x18005000e152c00040078a3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28012 : (runProg 6 (evenMask 217) (s28012,get4 s28012 0) p28012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  intro h16 h27 h39 h46 h62 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s28012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4352 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z750 u13 13) u47 47),(R Z6188 u88 88),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1581 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u120 Z2880 120)⟩,⟨⟨(R Z164 u36 36),(R Z4947 u48 48),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1007,(R Z6354 u88 88),Z1007,Z1007⟩,⟨(R Z1920 u103 103),(R (R Z7459 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3255⟩,⟨⟨Z328,(R (R Z5489 u42 42) u48 48),Z328,Z328⟩,⟨Z1194,Z6524,Z1194,Z1194⟩,⟨Z2242,Z7739,Z2242,Z2242⟩,Z3542⟩,⟨⟨Z509,Z6034,Z509,Z509⟩,⟨(R u27 Z1414 27),Z6744,(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u49 Z2528 49),Z3843⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4602 u38 38) u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,(R (R Z6234 u16 16) u80 80),Z894,Z894⟩,⟨(R Z1655 u80 80),(R Z7308 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u62 Z2964 62)⟩,⟨⟨Z184,(R (R Z5097 u14 14) u48 48),Z184,Z184⟩,⟨(R u29 Z1050 29),Z6412,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),Z7500,(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,Z3317⟩,⟨⟨Z357,(R (R Z5620 u38 38) u48 48),Z357,Z357⟩,⟨(R Z1223 u56 56),Z6564,(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u124 (R u100 Z2288 100) 124),Z3594⟩,⟨⟨Z556,Z6068,Z556,Z556⟩,⟨(R u124 Z1457 124),Z6817,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u49 Z2579 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4768,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z933,Z6276,Z933,Z933⟩,⟨(R u100 Z1751 100),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u124 Z3031 124)⟩,⟨⟨Z259,(R Z5263 u48 48),Z259,Z259⟩,⟨Z1114,Z6444,Z1114,Z1114⟩,⟨(R u109 Z2128 109),(R Z7568 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3357⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5956,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1333,Z6614,Z1333,Z1333⟩,(R u109 Z2424 109),Z3644⟩,⟨⟨Z585,Z6106,Z585,Z585⟩,⟨(R u93 Z1491 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2652 u36 36) u60 60),(R Z4104 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4820,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z991,(R (R Z6316 u16 16) u80 80),Z991,Z991⟩,⟨(R u100 Z1849 100),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨Z292,(R Z5368 u48 48),Z292,Z292⟩,⟨Z1155,(R Z6480 u88 88),Z1155,Z1155⟩,⟨(R (R Z2210 u41 41) u47 47),(R Z7659 u88 88),(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,Z3489⟩,⟨⟨Z488,Z5996,Z488,Z488⟩,⟨Z1358,(R Z6664 u116 116),Z1358,Z1358⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨(R Z616 u80 80),Z6144,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z7072 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u120 Z2776 120),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4403 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z6198,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩,⟨⟨Z172,Z4980,Z172,Z172⟩,⟨Z1014,Z6368,Z1014,Z1014⟩,⟨Z1963,(R (R Z7472 u16 16) u80 80),Z1963,Z1963⟩,Z3261⟩,⟨⟨Z334,(R Z5514 u42 42),Z334,Z334⟩,⟨(R Z1198 u88 88),Z6538,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2269,Z3550⟩,⟨⟨(R u27 Z518 27),(R (R Z6042 u16 16) u80 80),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1419 27),(R Z6767 u88 88),(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u49 Z2532 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4655 u42 42) u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R Z6246 u88 88),Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7332 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2982⟩,⟨⟨Z188,(R (R (R Z5160 u14 14) u38 38) u48 48),Z188,Z188⟩,⟨(R u93 Z1077 93),Z6420,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u120 (R u100 Z2068 100) 120),(R Z7505 u88 88),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,Z3324⟩,⟨⟨Z365,(R (R Z5718 u38 38) u42 42),Z365,Z365⟩,⟨(R u93 Z1286 93),Z6576,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2321 109),Z3615⟩,⟨⟨(R Z562 u91 91),(R Z6078 u116 116),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1469 29),(R Z6824 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2590 49),Z3982⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4784,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z944 27),Z6288,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1755,(R (R (R Z7405 u16 16) u80 80) u116 116),Z1755,Z1755⟩,(R Z3051 u91 91)⟩,⟨⟨Z276,(R Z5306 u48 48),Z276,Z276⟩,⟨Z1128,(R Z6456 u88 88),Z1128,Z1128⟩,⟨Z2177,Z7587,Z2177,Z2177⟩,Z3382⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5968,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1342,(R Z6630 u116 116),Z1342,Z1342⟩,(R (R Z2485 u80 80) u110 110),Z3684⟩,⟨⟨(R Z591 u16 16),Z6114,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1496 93),(R Z6971 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2708 113),(R (R Z4156 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4854 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,(R (R Z6324 u16 16) u80 80),Z995,Z995⟩,⟨(R u100 Z1857 100),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z296,(R Z5397 u42 42),Z296,Z296⟩,⟨Z1167,(R Z6488 u88 88),Z1167,Z1167⟩,⟨Z2224,(R Z7669 u88 88),Z2224,Z2224⟩,Z3498⟩,⟨⟨Z496,(R Z6008 u116 116),Z496,Z496⟩,⟨(R u27 Z1369 27),Z6676,(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u113 Z2515 113),Z3774⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6152,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u126 126),(R (R Z7080 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u39 Z2804 39),Z4289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4451 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6208,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1624,(R Z7231 u88 88),Z1624,Z1624⟩,(R u113 Z2921 113)⟩,⟨⟨(R u100 Z176 100),(R Z5036 u42 42),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1029,Z6382,Z1029,Z1029⟩,⟨(R Z1972 u110 110),(R (R Z7481 u16 16) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R Z3289 u48 48) u56 56) u60 60)⟩,⟨⟨(R Z348 u103 103),(R (R Z5552 u38 38) u42 42),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1204,(R Z6548 u116 116),Z1204,Z1204⟩,(R u124 (R u100 Z2276 100) 124),Z3572⟩,⟨⟨(R u27 Z528 27),Z6052,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1427,(R (R Z6782 u16 16) u80 80),Z1427,Z1427⟩,(R u113 Z2556 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4676 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,Z6256,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7337 u88 88) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z226 65),(R Z5203 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R Z6428 u116 116),Z1095,Z1095⟩,⟨(R u120 (R u100 Z2073 100) 120),Z7518,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3328⟩,⟨⟨(R Z374 u16 16),(R Z5746 u48 48),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1307,Z6584,Z1307,Z1307⟩,(R u109 Z2325 109),Z3619⟩,⟨⟨Z567,Z6086,Z567,Z567⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6838,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2614 113),(R Z4016 u38 38)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4794 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z972,(R (R Z6300 u16 16) u80 80),Z972,Z972⟩,⟨(R Z1789 u36 36),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u124 Z3084 124)⟩,⟨⟨Z284,(R Z5322 u48 48),Z284,Z284⟩,⟨(R Z1144 u88 88),(R Z6464 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2184 u110 110),(R Z7635 u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3434⟩,⟨⟨(R u65 Z446 65),Z5978,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z6640,Z1347,Z1347⟩,(R u49 Z2496 49),Z3719⟩,⟨⟨Z599,(R Z6124 u88 88),Z599,Z599⟩,⟨(R u29 Z1501 29),Z6992,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2720 113),(R (R Z4172 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4897 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,(R (R Z6332 u16 16) u80 80),Z999,Z999⟩,⟨(R u100 Z1866 100),(R (R Z7434 u16 16) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u62 (R u46 Z3170 46) 62)⟩,⟨⟨Z300,(R Z5411 u48 48),Z300,Z300⟩,⟨Z1172,Z6500,Z1172,Z1172⟩,⟨Z2233,(R (R Z7674 u88 88) u116 116),Z2233,Z2233⟩,Z3512⟩,⟨⟨Z500,Z6016,Z500,Z500⟩,⟨(R u27 Z1377 27),Z6696,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u113 Z2519 113),Z3797⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6162,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1556 29),Z7106,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u120 Z2818 120),(R Z4295 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4534 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6218,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1630 u16 16),(R (R Z7299 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u100 Z180 100),(R (R Z5068 u14 14) u48 48),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z6402 u88 88),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u39 Z1983 39),Z7490,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u120 Z3298 120)⟩,⟨⟨(R Z352 u103 103),(R Z5580 u48 48),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1212,Z6556,Z1212,Z1212⟩,(R u100 Z2283 100),Z3578⟩,⟨⟨Z543,Z6060,Z543,Z543⟩,⟨(R u124 Z1452 124),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u124 Z1452 124),(R u124 Z1452 124)⟩,Z2575,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,Z6264,Z929,Z929⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7342 u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u27 Z3018 27)⟩,⟨⟨(R u65 Z239 65),(R Z5230 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1106,Z6436,Z1106,Z1106⟩,⟨(R u109 Z2115 109),(R Z7553 u116 116),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3339⟩,⟨⟨Z380,(R (R Z5838 u42 42) u48 48),Z380,Z380⟩,⟨Z1327,Z6596,Z1327,Z1327⟩,(R u109 Z2411 109),Z3635⟩,⟨⟨Z575,Z6094,Z575,Z575⟩,⟨(R u93 Z1487 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2626 u116 116),Z4066⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4804 u38 38),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u91 91),(R (R Z6308 u16 16) u80 80),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1817 u103 103),(R (R Z7422 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z3091 124)⟩,⟨⟨Z288,Z5339,Z288,Z288⟩,⟨Z1148,(R (R Z6472 u88 88) u116 116),Z1148,Z1148⟩,⟨Z2197,(R Z7642 u88 88),Z2197,Z2197⟩,Z3464⟩,⟨⟨Z462,Z5988,Z462,Z462⟩,⟨Z1354,(R Z6654 u116 116),Z1354,Z1354⟩,(R u113 Z2507 113),Z3726⟩,⟨⟨(R Z612 u80 80),Z6134,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7068 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u120 Z2763 120),(R Z4234 u48 48)⟩⟩,⟨⟨⟨Z141,Z4939,Z141,Z141⟩,⟨Z1003,(R (R Z6342 u16 16) u80 80),Z1003,Z1003⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R (R Z7438 u16 16) u80 80) u116 116),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R Z3233 u61 61)⟩,⟨⟨(R u39 Z309 39),(R Z5438 u48 48),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1190,(R Z6512 u116 116),Z1190,Z1190⟩,⟨Z2238,(R Z7683 u88 88),Z2238,Z2238⟩,Z3536⟩,⟨⟨Z504,Z6024,Z504,Z504⟩,⟨(R u27 Z1383 27),(R (R Z6716 u16 16) u80 80),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u49 Z2524 49),Z3813⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z6178,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R u27 Z1566 27) 29),(R Z7111 u88 88),(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,(R Z2839 u103 103),(R Z4336 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4378,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z767,Z6192,Z767,Z767⟩,⟨(R u93 Z1582 93),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,⟨⟨(R Z165 u36 36),Z4951,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1008,(R Z6356 u88 88),Z1008,Z1008⟩,⟨Z1957,(R (R (R Z7462 u16 16) u80 80) u116 116),Z1957,Z1957⟩,Z3258⟩,⟨⟨Z329,(R Z5494 u48 48),Z329,Z329⟩,⟨(R Z1195 u88 88),Z6528,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R (R (R Z2263 u36 36) u42 42) u48 48) u60 60),Z3545⟩,⟨⟨Z510,Z6036,Z510,Z510⟩,⟨(R u27 Z1415 27),(R (R Z6749 u16 16) u80 80),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u49 Z2529 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4603 u38 38) u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,Z6238,Z905,Z905⟩,⟨(R (R Z1656 u80 80) u88 88),Z7309,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R u100 Z185 100),(R (R Z5110 u14 14) u48 48),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u29 Z1051 29),Z6414,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),(R Z7501 u88 88),(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,Z3318⟩,⟨⟨Z359,(R (R Z5633 u42 42) u48 48),Z359,Z359⟩,⟨(R Z1224 u56 56),Z6568,(R Z1224 u56 56),(R Z1224 u56 56)⟩,(R u109 Z2318 109),Z3595⟩,⟨⟨(R Z559 u91 91),Z6070,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u124 Z1458 124),(R Z6818 u88 88),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2586 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4770,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,Z6278,Z934,Z934⟩,⟨(R u100 Z1752 100),(R (R Z7400 u16 16) u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z268 u14 14),(R (R Z5280 u38 38) u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1116,Z6448,Z1116,Z1116⟩,⟨Z2133,(R (R Z7572 u88 88) u116 116),Z2133,Z2133⟩,Z3359⟩,⟨⟨(R Z402 u88 88),Z5958,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1335,Z6616,Z1335,Z1335⟩,Z2478,Z3647⟩,⟨⟨(R Z586 u16 16),Z6108,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R Z2653 u36 36) u56 56) u60 60),(R Z4126 u14 14)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4821 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,(R (R Z6318 u16 16) u80 80),Z992,Z992⟩,⟨(R u100 Z1851 100),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z293,(R (R Z5383 u38 38) u42 42),Z293,Z293⟩,⟨Z1158,(R Z6482 u88 88),Z1158,Z1158⟩,⟨(R (R Z2211 u41 41) u47 47),(R Z7666 u88 88),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,Z3491⟩,⟨⟨Z489,Z6000,Z489,Z489⟩,⟨Z1359,(R Z6666 u116 116),Z1359,Z1359⟩,(R u113 Z2512 113),Z3765⟩,⟨⟨(R Z617 u80 80),(R Z6146 u116 116),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2785 u126 126),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4404 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z6200,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1595 93),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩,⟨⟨Z173,(R Z4986 u48 48),Z173,Z173⟩,⟨Z1017,Z6374,Z1017,Z1017⟩,⟨Z1966,(R (R (R Z7476 u16 16) u80 80) u116 116),Z1966,Z1966⟩,Z3263⟩,⟨⟨Z340,(R Z5516 u48 48),Z340,Z340⟩,⟨(R Z1199 u88 88),Z6540,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u100 Z2270 100),Z3563⟩,⟨⟨Z519,Z6046,Z519,Z519⟩,⟨(R u27 Z1421 27),(R (R Z6779 u16 16) u80 80),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u113 Z2553 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4656 u42 42) u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R Z6248 u88 88),Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7334 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5173 u14 14) u42 42) u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z6422,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z2069 100),(R (R Z7506 u88 88) u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3325⟩,⟨⟨Z366,(R (R Z5720 u38 38) u48 48),Z366,Z366⟩,⟨(R u93 Z1287 93),(R Z6578 u116 116),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2322 109),Z3616⟩,⟨⟨(R Z563 u91 91),(R Z6080 u116 116),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1473 29),(R Z6826 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2591 49),Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4785,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,(R (R Z6294 u16 16) u80 80),Z959,Z959⟩,⟨Z1756,(R (R Z7408 u16 16) u80 80),Z1756,Z1756⟩,(R u124 Z3079 124)⟩,⟨⟨Z277,Z5313,Z277,Z277⟩,⟨Z1140,(R Z6458 u88 88),Z1140,Z1140⟩,⟨Z2178,(R Z7622 u116 116),Z2178,Z2178⟩,Z3395⟩,⟨⟨Z406,(R (R Z5970 u16 16) u80 80),Z406,Z406⟩,⟨Z1344,(R Z6632 u116 116),Z1344,Z1344⟩,(R (R Z2487 u80 80) u110 110),Z3690⟩,⟨⟨Z593,Z6118,Z593,Z593⟩,⟨(R u93 Z1497 93),(R Z6973 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2713 113),(R (R Z4169 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4871 u38 38) u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z996,(R (R (R Z6326 u16 16) u80 80) u116 116),Z996,Z996⟩,⟨(R u100 Z1859 100),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z297,(R (R Z5398 u42 42) u48 48),Z297,Z297⟩,⟨Z1169,(R Z6492 u88 88),Z1169,Z1169⟩,⟨Z2225,(R Z7671 u88 88),Z2225,Z2225⟩,Z3500⟩,⟨⟨Z497,Z6010,Z497,Z497⟩,⟨(R u27 Z1370 27),Z6680,(R u27 Z1370 27),(R u27 Z1370 27)⟩,(R u113 Z2516 113),Z3793⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6154,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R Z7081 u16 16) u80 80),Z1553,Z1553⟩,(R u39 Z2807 39),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4452 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z6210 u116 116),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u100 Z177 100),(R (R Z5037 u42 42) u48 48),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1037 u88 88) u116 116),Z6384,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z1974 u110 110),(R (R Z7484 u16 16) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R Z349 u103 103),(R (R Z5554 u38 38) u48 48),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1206,Z6550,Z1206,Z1206⟩,(R u100 Z2277 100),Z3574⟩,⟨⟨(R u27 Z531 27),(R Z6054 u88 88),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1430,(R (R Z6784 u16 16) u80 80),Z1430,Z1430⟩,(R u113 Z2557 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4706 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,Z6258,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7338 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2999⟩,⟨⟨(R u65 Z227 65),Z5209,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,Z6430,Z1096,Z1096⟩,⟨(R u120 (R u100 Z2075 100) 120),Z7521,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3333⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5797 u38 38) u42 42) u48 48),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1316,Z6586,Z1316,Z1316⟩,(R u109 Z2326 109),Z3620⟩,⟨⟨Z569,Z6088,Z569,Z569⟩,⟨(R u93 Z1484 93),Z6839,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2615 113),(R Z4030 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4798,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z983 u91 91),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u100 Z1799 100),(R (R Z7412 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u124 Z3085 124)⟩,⟨⟨Z285,Z5329,Z285,Z285⟩,⟨(R Z1145 u88 88),(R Z6466 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2185 u110 110),(R Z7636 u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3460⟩,⟨⟨(R u65 Z447 65),Z5980,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z6644,Z1348,Z1348⟩,(R u49 Z2497 49),Z3721⟩,⟨⟨Z601,Z6128,Z601,Z601⟩,⟨(R u29 Z1502 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2731,Z4194⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4916 u14 14) u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1000,(R (R Z6334 u16 16) u80 80),Z1000,Z1000⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z7435 u16 16) u80 80),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z303,Z5420,Z303,Z303⟩,⟨Z1173,Z6502,Z1173,Z1173⟩,⟨Z2235,(R (R Z7675 u88 88) u116 116),Z2235,Z2235⟩,Z3527⟩,⟨⟨Z501,Z6018,Z501,Z501⟩,⟨(R u27 Z1380 27),Z6700,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u113 Z2521 113),Z3799⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6164,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1557 29),(R Z7107 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u120 Z2820 120),(R Z4296 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4535 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6220,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1631 u16 16),(R (R Z7303 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2942⟩,⟨⟨Z181,(R (R Z5081 u14 14) u42 42),Z181,Z181⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z6404 u88 88),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u39 Z1984 39),Z7492,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u120 Z3299 120)⟩,⟨⟨Z353,(R Z5599 u38 38),Z353,Z353⟩,⟨Z1213,Z6558,Z1213,Z1213⟩,(R u124 Z2284 124),Z3589⟩,⟨⟨Z545,Z6062,Z545,Z545⟩,⟨Z1453,(R (R Z6791 u16 16) u80 80),Z1453,Z1453⟩,(R u49 Z2576 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4746 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,Z6268,Z930,Z930⟩,⟨(R (R Z1736 u36 36) u42 42),Z7352,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u124 Z3026 124)⟩,⟨⟨Z244,(R Z5238 u38 38),Z244,Z244⟩,⟨Z1107,Z6438,Z1107,Z1107⟩,⟨(R u109 Z2116 109),(R Z7556 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3351⟩,⟨⟨Z383,(R (R Z5846 u42 42) u48 48),Z383,Z383⟩,⟨Z1328,Z6600,Z1328,Z1328⟩,(R u109 Z2412 109),Z3639⟩,⟨⟨Z579,Z6096,Z579,Z579⟩,⟨(R u93 Z1488 93),(R Z6920 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z4078⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4806 u42 42),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z988 u91 91),(R (R Z6310 u16 16) u80 80),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u100 Z1845 100),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u124 Z3094 124)⟩,⟨⟨Z289,Z5341,Z289,Z289⟩,⟨Z1149,(R Z6474 u88 88),Z1149,Z1149⟩,⟨Z2198,(R Z7643 u88 88),Z2198,Z2198⟩,Z3465⟩,⟨⟨Z473,Z5990,Z473,Z473⟩,⟨Z1355,(R Z6656 u116 116),Z1355,Z1355⟩,(R u113 Z2508 113),Z3729⟩,⟨⟨(R Z613 u80 80),Z6136,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7069 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u120 Z2764 120),(R Z4235 u48 48)⟩⟩,⟨⟨⟨Z147,Z4941,Z147,Z147⟩,⟨Z1004,(R (R Z6344 u16 16) u80 80),Z1004,Z1004⟩,⟨(R u109 Z1905 109),(R (R Z7442 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z3234 u47 47) u61 61)⟩,⟨⟨(R u39 Z310 39),(R Z5459 u48 48),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1191,Z6516,Z1191,Z1191⟩,⟨Z2239,Z7688,Z2239,Z2239⟩,Z3538⟩,⟨⟨Z506,Z6028,Z506,Z506⟩,⟨(R u27 Z1384 27),Z6720,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u49 Z2525 49),Z3816⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z6182,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1567 29),(R (R Z7112 u88 88) u116 116),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u120 Z2868 120),(R Z4349 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4388 u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z6194,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩,⟨⟨(R Z166 u36 36),(R Z4961 u48 48),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1009,Z6362,Z1009,Z1009⟩,⟨Z1960,(R (R Z7464 u16 16) u80 80),Z1960,Z1960⟩,Z3259⟩,⟨⟨Z331,(R Z5502 u48 48),Z331,Z331⟩,⟨(R Z1196 u88 88),Z6534,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R (R Z2266 u36 36) u42 42) u60 60),Z3546⟩,⟨⟨Z511,Z6038,Z511,Z511⟩,⟨(R u27 Z1416 27),(R Z6752 u88 88),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u49 Z2530 49),Z3854⟩⟩,⟨⟨⟨Z35,(R (R Z4604 u38 38) u48 48),Z35,Z35⟩,⟨Z906,Z6242,Z906,Z906⟩,⟨(R (R Z1657 u80 80) u88 88),Z7319,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u100 Z186 100),(R (R Z5122 u14 14) u48 48),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u93 Z1070 93),Z6416,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,(R Z7502 u88 88),Z2030,Z2030⟩,Z3319⟩,⟨⟨Z360,(R Z5638 u48 48),Z360,Z360⟩,⟨(R Z1227 u56 56),Z6570,(R Z1227 u56 56),(R Z1227 u56 56)⟩,(R u109 Z2319 109),Z3613⟩,⟨⟨Z560,Z6074,Z560,Z560⟩,⟨(R u124 Z1459 124),(R Z6822 u88 88),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u49 Z2588 49),Z3890⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4771,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z6280,Z936,Z936⟩,⟨(R u100 Z1753 100),(R (R Z7402 u16 16) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z3037⟩,⟨⟨(R Z270 u38 38),(R (R Z5293 u42 42) u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1117,(R Z6452 u88 88),Z1117,Z1117⟩,⟨Z2170,(R Z7577 u88 88),Z2170,Z2170⟩,Z3366⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5960,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1336,Z6620,Z1336,Z1336⟩,(R (R Z2483 u80 80) u110 110),Z3649⟩,⟨⟨(R Z588 u16 16),(R (R Z6110 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2654 u36 36) u56 56) u60 60),(R Z4128 u14 14)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4833 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,(R (R Z6320 u16 16) u80 80),Z993,Z993⟩,⟨(R u100 Z1853 100),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨Z294,(R (R Z5385 u38 38) u48 48),Z294,Z294⟩,⟨Z1160,(R Z6484 u88 88),Z1160,Z1160⟩,⟨(R (R Z2215 u41 41) u47 47),(R (R Z7667 u88 88) u116 116),(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,Z3495⟩,⟨⟨Z491,Z6004,Z491,Z491⟩,⟨(R u27 Z1362 27),(R Z6668 u116 116),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u113 Z2513 113),Z3767⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6148 u116 116),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z7075 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2787,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4426,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,Z6202,Z776,Z776⟩,⟨(R Z1604 u91 91),(R (R Z7200 u16 16) u80 80),(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u100 Z174 100),(R Z5007 u48 48),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1018,(R Z6378 u116 116),Z1018,Z1018⟩,⟨Z1969,(R (R (R Z7477 u16 16) u80 80) u116 116),Z1969,Z1969⟩,Z3264⟩,⟨⟨Z343,Z5520,Z343,Z343⟩,⟨Z1202,Z6544,Z1202,Z1202⟩,(R u124 Z2271 124),Z3564⟩,⟨⟨(R u27 Z522 27),Z6048,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1424,(R (R Z6780 u16 16) u80 80),Z1424,Z1424⟩,(R u113 Z2554 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4673 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z6252,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7335 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z218 u13 13) u37 37),(R (R Z5178 u14 14) u48 48),(R (R Z218 u13 13) u37 37),(R (R Z218 u13 13) u37 37)⟩,⟨(R u93 Z1083 93),Z6424,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u120 Z2070 120),(R Z7508 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3326⟩,⟨⟨Z369,(R (R Z5733 u42 42) u48 48),Z369,Z369⟩,⟨(R u93 Z1299 93),(R Z6580 u116 116),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2323 109),Z3617⟩,⟨⟨(R Z564 u91 91),Z6082,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1474 29),(R Z6828 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2612 113),Z3994⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4788,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z968,(R (R Z6296 u16 16) u80 80),Z968,Z968⟩,⟨Z1763,(R (R Z7409 u16 16) u80 80),Z1763,Z1763⟩,(R u124 Z3081 124)⟩,⟨⟨Z281,Z5316,Z281,Z281⟩,⟨(R Z1142 u88 88),(R Z6460 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2182,(R Z7633 u88 88),Z2182,Z2182⟩,Z3397⟩,⟨⟨(R u1 Z408 1),(R (R Z5972 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z6636,Z1345,Z1345⟩,(R u49 Z2490 49),Z3691⟩,⟨⟨Z594,Z6120,Z594,Z594⟩,⟨(R u93 Z1498 93),(R Z6975 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2714 113),(R (R Z4170 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4884 u42 42) u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,(R (R (R Z6328 u16 16) u80 80) u116 116),Z997,Z997⟩,⟨(R u100 Z1862 100),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z298,(R Z5403 u48 48),Z298,Z298⟩,⟨Z1170,Z6494,Z1170,Z1170⟩,⟨Z2230,(R Z7672 u88 88),Z2230,Z2230⟩,Z3505⟩,⟨⟨Z498,Z6012,Z498,Z498⟩,⟨(R u27 Z1374 27),Z6692,(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u113 Z2517 113),Z3794⟩,⟨⟨Z714,Z6156,Z714,Z714⟩,⟨(R u29 (R u27 Z1554 27) 29),(R Z7095 u88 88),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,(R u120 Z2815 120),(R Z4293 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4526 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z6212 u116 116),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1628,(R (R Z7296 u16 16) u80 80),Z1628,Z1628⟩,(R u113 Z2928 113)⟩,⟨⟨Z178,(R Z5042 u48 48),Z178,Z178⟩,⟨(R (R Z1038 u88 88) u116 116),Z6386,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z1975 u110 110),(R (R Z7486 u16 16) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z350 u103 103),(R (R Z5567 u42 42) u48 48),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1207,Z6552,Z1207,Z1207⟩,(R u124 Z2278 124),Z3575⟩,⟨⟨Z539,(R Z6056 u88 88),Z539,Z539⟩,⟨Z1450,(R (R Z6785 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2558 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4707 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z6260,Z926,Z926⟩,⟨Z1712,(R Z7339 u88 88),Z1712,Z1712⟩,(R u27 Z3012 27)⟩,⟨⟨(R u65 Z232 65),(R Z5217 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,Z6432,Z1101,Z1101⟩,⟨(R u120 Z2076 120),(R Z7533 u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3335⟩,⟨⟨(R Z378 u16 16),(R (R Z5802 u38 38) u48 48),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1322,Z6588,Z1322,Z1322⟩,(R (R u109 Z2328 109) u110 110),Z3632⟩,⟨⟨Z573,Z6090,Z573,Z573⟩,⟨(R u93 Z1485 93),(R Z6873 u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2616 113),(R Z4031 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u91 91),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u100 Z1800 100),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u124 Z3088 124)⟩,⟨⟨Z286,(R Z5331 u38 38),Z286,Z286⟩,⟨Z1146,(R Z6468 u88 88),Z1146,Z1146⟩,⟨(R Z2188 u110 110),(R (R Z7637 u88 88) u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3462⟩,⟨⟨Z455,(R Z5984 u88 88),Z455,Z455⟩,⟨Z1349,Z6648,Z1349,Z1349⟩,(R u49 Z2505 49),Z3722⟩,⟨⟨Z605,Z6130,Z605,Z605⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z7056 u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2734,Z4198⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4932 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,(R (R Z6336 u16 16) u80 80),Z1001,Z1001⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z7436 u16 16) u80 80),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z3211⟩,⟨⟨(R u39 Z307 39),(R Z5422 u38 38),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1174,Z6504,Z1174,Z1174⟩,⟨Z2236,(R (R Z7676 u88 88) u116 116),Z2236,Z2236⟩,Z3528⟩,⟨⟨Z502,Z6020,Z502,Z502⟩,⟨(R u27 Z1381 27),Z6708,(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2522,Z3800⟩,⟨⟨(R Z722 u110 110),Z6168,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 (R u27 Z1564 27) 29),(R Z7108 u88 88),(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,(R u120 Z2822 120),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4536 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6224,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7305 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2946⟩,⟨⟨(R u100 Z182 100),(R (R Z5083 u14 14) u48 48),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1042,Z6408,Z1042,Z1042⟩,⟨(R u39 Z1987 39),(R Z7495 u116 116),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z354,(R Z5603 u48 48),Z354,Z354⟩,⟨Z1215,Z6560,Z1215,Z1215⟩,(R u124 (R u100 Z2285 100) 124),Z3591⟩,⟨⟨Z547,Z6064,Z547,Z547⟩,⟨(R u124 Z1454 124),(R Z6794 u88 88),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u49 Z2577 49),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4752 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z931,(R Z6270 u116 116),Z931,Z931⟩,⟨(R u100 Z1749 100),Z7353,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u124 Z3028 124)⟩,⟨⟨Z247,(R Z5242 u48 48),Z247,Z247⟩,⟨Z1108,Z6440,Z1108,Z1108⟩,⟨(R u109 Z2121 109),Z7562,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3352⟩,⟨⟨Z386,(R Z5856 u48 48),Z386,Z386⟩,⟨Z1329,(R Z6606 u116 116),Z1329,Z1329⟩,(R u109 Z2420 109),Z3641⟩,⟨⟨Z580,Z6102,Z580,Z580⟩,⟨(R u93 Z1489 93),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2650 u56 56) u60 60),(R Z4102 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4808 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,(R (R Z6312 u16 16) u80 80),Z989,Z989⟩,⟨(R u100 Z1846 100),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u124 Z3097 124)⟩,⟨⟨Z290,(R Z5345 u42 42),Z290,Z290⟩,⟨Z1151,(R Z6476 u88 88),Z1151,Z1151⟩,⟨Z2199,(R (R Z7646 u88 88) u116 116),Z2199,Z2199⟩,Z3467⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z5992,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1356,(R Z6658 u116 116),Z1356,Z1356⟩,(R u113 Z2509 113),Z3730⟩,⟨⟨(R Z614 u80 80),Z6138,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u120 Z2772 120),(R Z4236 u48 48)⟩⟩,⟨⟨⟨Z158,(R Z4945 u42 42),Z158,Z158⟩,⟨Z1005,(R (R Z6348 u16 16) u80 80),Z1005,Z1005⟩,⟨(R u109 Z1906 109),(R (R Z7451 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z3235 u47 47) u61 61)⟩,⟨⟨(R u39 Z320 39),(R (R Z5476 u38 38) u48 48),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1192,Z6518,Z1192,Z1192⟩,⟨Z2240,(R Z7719 u116 116),Z2240,Z2240⟩,Z3539⟩,⟨⟨Z507,Z6030,Z507,Z507⟩,⟨(R u27 Z1385 27),(R (R Z6733 u16 16) u80 80),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u49 Z2526 49),Z3823⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6184,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1568 29),Z7128,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u120 Z2869 120),(R Z4350 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4402 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z772 u80 80),Z6196,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨(R Z167 u36 36),(R Z4974 u48 48),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1010,Z6366,Z1010,Z1010⟩,⟨Z1962,(R (R Z7466 u16 16) u80 80),Z1962,Z1962⟩,Z3260⟩,⟨⟨Z332,Z5510,Z332,Z332⟩,⟨(R Z1197 u88 88),Z6536,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R (R (R Z2268 u36 36) u42 42) u48 48) u60 60),Z3547⟩,⟨⟨Z512,Z6040,Z512,Z512⟩,⟨(R u27 Z1418 27),(R (R Z6764 u16 16) u80 80),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u49 Z2531 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4653 u42 42) u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z6244,Z907,Z907⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7320 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u100 Z187 100),(R (R Z5143 u14 14) u48 48),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u93 Z1076 93),Z6418,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R (R Z2056 u36 36) u38 38) u48 48) u56 56),(R Z7503 u88 88),(R (R (R (R Z2056 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2056 u36 36) u38 38) u48 48) u56 56)⟩,Z3320⟩,⟨⟨Z363,(R Z5646 u48 48),Z363,Z363⟩,⟨(R u29 (R u27 Z1255 27) 29),Z6572,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R u109 Z2320 109),Z3614⟩,⟨⟨(R Z561 u91 91),Z6076,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R Z1460 u91 91),(R (R Z6823 u88 88) u116 116),(R Z1460 u91 91),(R Z1460 u91 91)⟩,(R u49 Z2589 49),(R Z3980 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4779 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z941 27),Z6284,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u100 Z1754 100),(R (R Z7403 u16 16) u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z3042⟩,⟨⟨Z275,(R Z5298 u48 48),Z275,Z275⟩,⟨Z1119,(R Z6454 u88 88),Z1119,Z1119⟩,⟨Z2176,(R Z7582 u116 116),Z2176,Z2176⟩,Z3375⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5962,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1337,Z6624,Z1337,Z1337⟩,(R (R Z2484 u80 80) u110 110),Z3651⟩,⟨⟨(R Z590 u16 16),(R (R Z6112 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z6945 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2682 49),(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4837,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z994,(R (R Z6322 u16 16) u80 80),Z994,Z994⟩,⟨(R u100 Z1855 100),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨Z295,(R Z5389 u38 38),Z295,Z295⟩,⟨Z1165,(R Z6486 u88 88),Z1165,Z1165⟩,⟨Z2223,(R Z7668 u88 88),Z2223,Z2223⟩,Z3496⟩,⟨⟨Z492,(R Z6006 u116 116),Z492,Z492⟩,⟨(R u27 Z1368 27),(R Z6672 u116 116),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u113 Z2514 113),Z3773⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6150,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u39 Z2801 39),(R Z4280 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4450 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6204,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z7203 u88 88),Z1606,Z1606⟩,(R u49 Z2908 49)⟩,⟨⟨Z175,(R (R Z5024 u38 38) u48 48),Z175,Z175⟩,⟨Z1023,(R Z6380 u116 116),Z1023,Z1023⟩,⟨(R Z1971 u110 110),(R (R (R Z7478 u16 16) u80 80) u116 116),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u62 Z3268 62)⟩,⟨⟨Z347,(R Z5537 u48 48),Z347,Z347⟩,⟨Z1203,(R Z6546 u116 116),Z1203,Z1203⟩,Z2272,Z3566⟩,⟨⟨(R u27 Z524 27),Z6050,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1425,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1425,Z1425⟩,(R u113 Z2555 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4675 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z6254,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7336 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z5186 u14 14) u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,(R Z6426 u116 116),Z1091,Z1091⟩,⟨(R u120 Z2072 120),(R Z7516 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3327⟩,⟨⟨Z372,(R Z5738 u48 48),Z372,Z372⟩,⟨(R Z1304 u91 91),Z6582,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u109 Z2324 109),Z3618⟩,⟨⟨Z565,Z6084,Z565,Z565⟩,⟨(R u29 Z1477 29),Z6831,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2613 113),Z4006⟩⟩,⟨⟨⟨Z88,Z4793,Z88,Z88⟩,⟨Z969,(R (R Z6298 u16 16) u80 80),Z969,Z969⟩,⟨Z1765,(R (R Z7410 u16 16) u80 80),Z1765,Z1765⟩,(R u124 Z3082 124)⟩,⟨⟨Z282,(R Z5318 u38 38),Z282,Z282⟩,⟨(R Z1143 u88 88),(R Z6462 u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2183 u110 110),(R Z7634 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3413⟩,⟨⟨(R u65 Z434 65),Z5974,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1346,Z6638,Z1346,Z1346⟩,(R u49 Z2495 49),Z3694⟩,⟨⟨Z595,(R Z6122 u88 88),Z595,Z595⟩,⟨(R u93 Z1499 93),Z6984,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2719 113),(R (R Z4171 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4889 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,(R (R Z6330 u16 16) u80 80),Z998,Z998⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u62 Z3169 62)⟩,⟨⟨Z299,Z5407,Z299,Z299⟩,⟨Z1171,Z6496,Z1171,Z1171⟩,⟨Z2231,(R (R Z7673 u88 88) u116 116),Z2231,Z2231⟩,Z3506⟩,⟨⟨Z499,Z6014,Z499,Z499⟩,⟨(R u27 Z1375 27),Z6694,(R u27 Z1375 27),(R u27 Z1375 27)⟩,(R u113 Z2518 113),Z3795⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6158,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1555 29),Z7096,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 Z2817 120),(R Z4294 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4530,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6216,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1629 u16 16),(R (R Z7298 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2933 113)⟩,⟨⟨Z179,(R Z5050 u48 48),Z179,Z179⟩,⟨(R Z1039 u116 116),Z6390,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1976 u110 110),(R Z7489 u88 88),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z351 u103 103),(R Z5572 u48 48),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1209,Z6554,Z1209,Z1209⟩,(R u124 (R u100 Z2282 100) 124),Z3577⟩,⟨⟨Z542,Z6058,Z542,Z542⟩,⟨Z1451,(R (R Z6786 u16 16) u80 80),Z1451,Z1451⟩,(R Z2574 u116 116),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4708 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z6262,Z927,Z927⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z7340 u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u27 Z3017 27)⟩,⟨⟨(R u65 Z233 65),Z5222,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,Z6434,Z1102,Z1102⟩,⟨(R u109 Z2110 109),(R Z7546 u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3337⟩,⟨⟨(R Z379 u16 16),(R (R Z5810 u38 38) u48 48),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1323,Z6592,Z1323,Z1323⟩,(R u109 Z2409 109),Z3633⟩,⟨⟨Z574,Z6092,Z574,Z574⟩,⟨(R u93 Z1486 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2617 113),(R Z4032 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4802,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,(R (R Z6306 u16 16) u80 80),Z985,Z985⟩,⟨(R u100 Z1801 100),(R (R Z7421 u16 16) u80 80),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u124 Z3090 124)⟩,⟨⟨Z287,(R Z5335 u48 48),Z287,Z287⟩,⟨(R Z1147 u88 88),(R (R Z6470 u88 88) u116 116),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2189,(R Z7639 u88 88),Z2189,Z2189⟩,Z3463⟩,⟨⟨Z459,Z5986,Z459,Z459⟩,⟨Z1353,Z6652,Z1353,Z1353⟩,(R u113 Z2506 113),Z3724⟩,⟨⟨Z611,Z6132,Z611,Z611⟩,⟨(R u29 Z1505 29),Z7057,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2757 u38 38) u56 56),Z4210⟩⟩,⟨⟨⟨Z139,Z4938,Z139,Z139⟩,⟨Z1002,(R (R Z6340 u16 16) u80 80),Z1002,Z1002⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z7437 u16 16) u80 80),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z3216⟩,⟨⟨Z308,(R Z5426 u48 48),Z308,Z308⟩,⟨Z1186,Z6508,Z1186,Z1186⟩,⟨Z2237,(R (R Z7677 u88 88) u116 116),Z2237,Z2237⟩,Z3531⟩,⟨⟨Z503,Z6022,Z503,Z503⟩,⟨(R u27 Z1382 27),Z6712,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u49 Z2523 49),Z3811⟩,⟨⟨Z724,Z6172,Z724,Z724⟩,⟨(R u29 (R u27 Z1565 27) 29),(R Z7109 u88 88),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,Z2831,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z6228,Z883,Z883⟩,⟨(R Z1654 u88 88),(R (R Z7306 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u62 Z2953 62)⟩,⟨⟨(R u100 Z183 100),(R (R Z5093 u14 14) u38 38),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u29 Z1044 29),Z6410,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1996 39),Z7497,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z356,Z5607,Z356,Z356⟩,⟨Z1218,Z6562,Z1218,Z1218⟩,(R u124 Z2287 124),Z3593⟩,⟨⟨Z551,Z6066,Z551,Z551⟩,⟨(R u124 Z1455 124),(R Z6806 u88 88),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2578 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4763 u14 14) u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R Z6272 u116 116),Z932,Z932⟩,⟨(R u100 Z1750 100),(R (R Z7398 u16 16) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u124 Z3030 124)⟩,⟨⟨Z250,Z5246,Z250,Z250⟩,⟨Z1111,Z6442,Z1111,Z1111⟩,⟨(R u109 Z2122 109),(R Z7567 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3353⟩,⟨⟨Z392,Z5954,Z392,Z392⟩,⟨Z1330,(R Z6608 u116 116),Z1330,Z1330⟩,(R u109 Z2421 109),Z3642⟩,⟨⟨Z581,Z6104,Z581,Z581⟩,⟨(R u93 Z1490 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2651 u36 36) u56 56),(R Z4103 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4815,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z990,(R (R Z6314 u16 16) u80 80),Z990,Z990⟩,⟨(R u100 Z1848 100),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨Z291,(R Z5347 u48 48),Z291,Z291⟩,⟨Z1154,(R Z6478 u88 88),Z1154,Z1154⟩,⟨Z2209,(R (R Z7654 u88 88) u116 116),Z2209,Z2209⟩,Z3488⟩,⟨⟨Z486,Z5994,Z486,Z486⟩,⟨Z1357,(R Z6660 u116 116),Z1357,Z1357⟩,(R u113 Z2510 113),Z3756⟩,⟨⟨Z615,Z6142,Z615,Z615⟩,⟨(R u93 Z1528 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u120 Z2773 120),Z4254⟩⟩,⟨⟨⟨Z162,Z4946,Z162,Z162⟩,⟨Z1006,Z6350,Z1006,Z1006⟩,⟨(R u109 Z1917 109),(R (R Z7452 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z321,(R Z5480 u38 38),Z321,Z321⟩,⟨Z1193,Z6520,Z1193,Z1193⟩,⟨Z2241,(R Z7722 u116 116),Z2241,Z2241⟩,Z3540⟩,⟨⟨Z508,Z6032,Z508,Z508⟩,⟨Z1413,(R Z6736 u88 88),Z1413,Z1413⟩,(R u49 Z2527 49),Z3830⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z6186 u88 88),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1569 29),(R Z7176 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u120 Z2874 120),(R Z4351 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28012 ok28012)
