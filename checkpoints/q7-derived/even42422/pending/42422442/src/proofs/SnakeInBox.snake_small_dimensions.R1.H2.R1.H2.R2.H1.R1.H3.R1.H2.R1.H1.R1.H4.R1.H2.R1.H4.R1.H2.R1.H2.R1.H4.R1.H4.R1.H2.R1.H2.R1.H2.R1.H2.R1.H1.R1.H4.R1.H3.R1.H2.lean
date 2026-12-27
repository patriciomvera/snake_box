import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s29314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 1144031964036055126) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 1130531059349127182) (lf 119311039013001) (lf 119311039013001)) (lf 15503777959)) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 100067101294636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418129) (lf 972886377069330459) (lf 62127843418129) (lf 62127843418129)) (lf 9372026984762366017710)) (node (node (lf 1140973577) (lf 12215148598) (lf 1140973577) (lf 1140973577)) (node (lf 516147) (lf 16912449620) (lf 516147) (lf 516147)) (node (lf 1108004270018969750) (lf 7674584201973245181964) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 140204310323415)) (node (node (lf 120958896808076) (lf 1080971124496269356) (lf 120958896808076) (lf 120958896808076)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 123709823844560) (lf 1153030369411907652) (lf 123709823844560) (lf 123709823844560)) (lf 141304224686305))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 11611185293) (lf 98965710602256) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710789) (lf 1130538756467507222) (lf 59928551710789) (lf 59928551710789)) (lf 109412288176133265261412394)) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 117659421818926) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206673) (lf 1130537661385048152) (lf 15101206673) (lf 15101206673)) (lf 17248952559)) (node (node (lf 14026940557) (lf 15033720928) (lf 14026940557) (lf 14026940557)) (node (lf 1126004373065187498) (lf 7895990175650529263644) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14564376776) (lf 1153051256509267982) (lf 14564376776) (lf 14564376776)) (lf 7852466233)) (node (node (lf 319523) (lf 963870381587324982) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 9298167925027583557696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892515) (lf 9002983994349209714758) (lf 1892515) (lf 1892515)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 11745452175) (lf 6641611572038928285712) (lf 11745452175) (lf 11745452175)) (node (lf 114912724033677) (lf 1130512369261789222) (lf 114912724033677) (lf 114912724033677)) (lf 132507057873069)) (node (node (lf 112710479126669) (lf 702640711203520528) (lf 112710479126669) (lf 112710479126669)) (node (lf 65425170161703) (lf 109963377180726) (lf 65425170161703) (lf 65425170161703)) (node (lf 1089988771729391762) (lf 140754334629998) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16443662547)) (node (node (lf 10182836931262867980292) (lf 878297595318222876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685058221) (lf 8264961094718503436332) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 8707800041680603316260) (lf 2056395) (lf 2056395)) (lf 14020088513050675216444)) (node (node (lf 8412526040113556504708) (lf 1144019869408149568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 138004682096667) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 1153056759033544792) (lf 7852564517) (lf 7852564517)) (lf 3195157))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 1417361) (lf 9371954874934276915216) (lf 1417361) (lf 1417361)) (node (lf 16040730767) (lf 1130537659237564472) (lf 16040730767) (lf 16040730767)) (lf 69826438324271)) (node (node (lf 1215997189231337478) (lf 1080971122617221136) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9076653869361651826838) (lf 112163608428616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 9002893888271801679880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 138554908754148)) (node (node (lf 118209782145171) (lf 1134996726765027356) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114341567) (lf 9371846805035894243374) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 8781587028970692018232) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902529086)) (node (node (lf 1908903) (lf 1080976071694614604) (lf 1908903) (lf 1908903)) (node (lf 99135754527527676485877828) (lf 140746615382024) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7047274535) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1135030264486920288) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 1130504671472320532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7584161893)) (node (node (lf 1188989885118226436) (lf 3441009) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 29140480991253) (lf 11543412780) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 1130534361642156102) (lf 62128917192721) (lf 62128917192721)) (lf 62129722695761)) (node (node (lf 44531361882121) (lf 13087801408) (lf 44531361882121) (lf 44531361882121)) (node (lf 352283) (lf 138552827412566) (lf 352283) (lf 352283)) (node (lf 48934106603593) (lf 7674737324360576057356) (lf 48934106603593) (lf 48934106603593)) (lf 1144050111280365750)) (node (node (lf 1228942) (lf 1144008874291871788) (lf 1228942) (lf 1228942)) (node (lf 1630403) (lf 9371954895824997842998) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 9076734940747651481668) (lf 843877) (lf 843877)) (lf 1157564759124345056))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 112159850332176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 1130511269615927332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943819)) (node (node (lf 42333143965709) (lf 3506557) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 139649654702126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353741) (lf 1130534363923857512) (lf 132506252353741) (lf 132506252353741)) (lf 17248952557)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 7527136358968959959068) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 9003056024455457079316) (lf 761939) (lf 761939)) (lf 1693418338057388088)) (node (node (lf 1466531) (lf 918839888039215168) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 8265105225299742343240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 8707836094666878156880) (lf 1990851) (lf 1990851)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 16040452239) (lf 7084360451406527102992) (lf 16040452239) (lf 16040452239)) (node (lf 130305886822541) (lf 1130533259983028262) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091597)) (node (node (lf 112711552835717) (lf 864780748316999696) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 140754334695542) (lf 64327135043605) (lf 64327135043605)) (lf 16309182643)) (node (node (lf 810733704834072708) (lf 878307490923020316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091053) (lf 810743596075876398) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 1153035864822644772) (lf 6510321741) (lf 6510321741)) (lf 141304224719069)) (node (node (lf 10846928735012479320070) (lf 963880277192015939) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 1130493675550572552) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 9076897092324469669996) (lf 15638241477) (lf 15638241477)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 1581201) (lf 100066027552796) (lf 1581201) (lf 1581201)) (node (lf 16040648847) (lf 1130512371275055172) (lf 16040648847) (lf 16040648847)) (lf 13503584176538450182190)) (node (node (lf 11745239183) (lf 1143993478645571600) (lf 11745239183) (lf 11745239183)) (node (lf 4362543159) (lf 131954818023496) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748167) (lf 8560181037701221892104) (lf 119311441748167) (lf 119311441748167)) (lf 138554908639412)) (node (node (lf 118209782145159) (lf 1144000075715338268) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564847) (lf 9298167915131978907694) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 9002983986652628320312) (lf 6510338135) (lf 6510338135)) (lf 141304358887615)) (node (node (lf 1351817) (lf 1135019264605519939) (lf 1351817) (lf 1351817)) (node (lf 110514274869385) (lf 1130512367516958732) (lf 110514274869385) (lf 110514274869385)) (lf 7986798663) (lf 3375405)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059428) (lf 1135039055815114819) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 1130538756333289492) (lf 1663051) (lf 1663051)) (lf 15638257865)) (node (node (lf 900799099506311300) (lf 3359091) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864341) (lf 138550008840236) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 1130522267685158992) (lf 14027432137) (lf 14027432137)) (lf 1657386792527921232)) (node (node (lf 79724190736521) (lf 13690830915) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548459) (lf 139653010145376) (lf 1548459) (lf 1548459)) (node (lf 53332287332425) (lf 9003074034455920082956) (lf 53332287332425) (lf 53332287332425)) (lf 9372058511608756486326)) (node (node (lf 4362313745) (lf 900827139535339566) (lf 4362313745) (lf 4362313745)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 9076770969544670511172) (lf 1892581) (lf 1892581)) (lf 1157564758318907584))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 34637770711055) (lf 131951059927056) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 1130531060825522212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129722712141)) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002857885867424645268) (lf 112162266251316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085524113) (lf 1130537662727225452) (lf 123709085524113) (lf 123709085524113)) (lf 16175145169)) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 9371810766343270563868) (lf 8389107765) (lf 8389107765)) (node (lf 778315) (lf 9076861016248450646038) (lf 778315) (lf 778315)) (lf 1040507)) (node (node (lf 10773348927598900822020) (lf 963875879145463872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503909063) (lf 9372081006510169096264) (lf 15503909063) (lf 15503909063)) (node (lf 7315726437) (lf 9076861048134287851600) (lf 7315726437) (lf 7315726437)) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 12953444525) (lf 8264961079325340647440) (lf 12953444525) (lf 12953444525)) (node (lf 8707854109071898132620) (lf 140754334040102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007368016167084)) (node (node (lf 7527046280383705464964) (lf 900799095143686160) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135801968418983) (lf 109964048269376) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974708232082422267924) (lf 7674584199774221926408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8389566565)) (node (node (lf 810733704834072708) (lf 918820090991370268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592311) (lf 819750795330633774) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 7674737338654227218470) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345131228)) (node (node (lf 12282355879) (lf 1135017068199903304) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1130512367248523272) (lf 44535120437257) (lf 44535120437257)) (lf 15906676901) (lf 3211553))) (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 10469670940) (lf 1466419) (lf 1466419)) (node (lf 130855843971214) (lf 1130522266879852612) (lf 130855843971214) (lf 130855843971214)) (lf 16175194343)) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 12416639157) (lf 117661435084876) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 8560226073697495678984) (lf 119311441649815) (lf 119311441649815)) (lf 7986896951)) (node (node (lf 1946329101) (lf 864785697394393132) (lf 1946329101) (lf 1946329101)) (node (lf 4362592313) (lf 8855355988668131672116) (lf 4362592313) (lf 4362592313)) (node (lf 6510338137) (lf 1153052358839484472) (lf 6510338137) (lf 6510338137)) (lf 1153061709118554302)) (node (node (lf 1908921) (lf 123151745450051) (lf 1908921) (lf 1908921)) (node (lf 128107668906183) (lf 1130537656284774412) (lf 128107668906183) (lf 128107668906183)) (lf 16577798375) (lf 3506477)))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 1144052852273938499) (lf 11611234445) (lf 11611234445)) (node (lf 1925323) (lf 1130512368188047382) (lf 1925323) (lf 1925323)) (lf 1080992019110461640)) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 105564793733166) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206729) (lf 140754334384208) (lf 15101206729) (lf 15101206729)) (lf 141303419363561)) (node (node (lf 114908697059465) (lf 1597524) (lf 114908697059465) (lf 114908697059465)) (node (lf 2056383) (lf 6420241642551826022428) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 1153056753933271052) (lf 123709622509769) (lf 123709622509769)) (lf 7986815033)) (node (node (lf 158333969596432) (lf 900818886352986164) (lf 158333969596432) (lf 158333969596432)) (node (lf 1026932878649893058) (lf 8265060184905422045248) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876131) (lf 8560226107782356140102) (lf 1876131) (lf 1876131)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 6420241635954756255760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 1130538757407031332) (lf 130305886871749) (lf 130305886871749)) (lf 62129722466349)) (node (node (lf 112710479093899) (lf 3539327) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 131953475846196) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 140754334613612) (lf 1728595) (lf 1728595)) (lf 7986913395)) (node (node (lf 1220629) (lf 774708756574732316) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 7674728330355460833316) (lf 1810635) (lf 1810635)) (lf 2056427)) (node (node (lf 12148056197) (lf 1080969474624847936) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 9372026971011221946454) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 9076861052532334362712) (lf 7852630117) (lf 7852630117)) (lf 3195149))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1543577607) (lf 1543577607)) (node (lf 1433745) (lf 7379562399781945344016) (lf 1433745) (lf 1433745)) (node (lf 16040730827) (lf 1130522266074546232) (lf 16040730827) (lf 16040730827)) (lf 9298240007367613317292)) (node (node (lf 1171471) (lf 89619862028304) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 123158187999296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (lf 7852433461)) (node (node (lf 1252047976952643590) (lf 1008895937198424092) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8523341879) (lf 7379562416274619760686) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 7674728341350577111096) (lf 8389369885) (lf 8389369885)) (lf 9335178535360133824700)) (node (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 1130533257969762312) (lf 57730333810761) (lf 57730333810761)) (lf 9003074085041038983332) (lf 3309861))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 138548935098396) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 1130538759554515012) (lf 62127843418185) (lf 62127843418185)) (lf 17114718443)) (node (node (lf 1433743) (lf 11677491246) (lf 1433743) (lf 1433743)) (node (lf 516157) (lf 139651667968076) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 1153040260990173192) (lf 135804116066455) (lf 135804116066455)) (lf 69826975260727)) (node (node (lf 121506572181645) (lf 918841537910636588) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559293) (lf 8265006136212335362102) (lf 17248559293) (lf 17248559293)) (node (lf 123709890961617) (lf 7969885260326791331908) (lf 123709890961617) (lf 123709890961617)) (lf 141304359002305)) (node (node (lf 3154485291) (lf 139646433132611) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 1130504671069667342) (lf 114912455598217) (lf 114912455598217)) (lf 16040911047) (lf 3457327))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 140754333843470) (lf 128107668906121) (lf 128107668906121)) (lf 9076870068535266164902)) (node (node (lf 9740205138888510980100) (lf 3342703) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 1130522267014070342) (lf 62128917192777) (lf 62128917192777)) (lf 1974385)) (node (node (lf 44531361898505) (lf 12214362166) (lf 44531361898505) (lf 44531361898505)) (node (lf 516139) (lf 17046683732) (lf 516139) (lf 516139)) (node (lf 1108003719927611542) (lf 7674674273965792755724) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204310323383)) (node (node (lf 990895282651824268) (lf 1135001675037114412) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 614467) (lf 8855401025763917086774) (lf 614467) (lf 614467)) (node (lf 140752589652184) (lf 7969930296323065118788) (lf 140752589652184) (lf 140752589652184)) (lf 141304224686273))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 15906218149) (lf 100065222246416) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162629) (lf 140754333909014) (lf 59928820162629) (lf 59928820162629)) (lf 16040960235)) (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025301) (lf 123156980039726) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948497) (lf 1130538760896692312) (lf 16174948497) (lf 16174948497)) (lf 16175194321)) (node (node (lf 14026940553) (lf 15033172035) (lf 14026940553) (lf 14026940553)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 123159866687688) (lf 7674584206371291693076) (lf 123159866687688) (lf 123159866687688)) (lf 7047159865)) (node (node (lf 1351843) (lf 1135007169977540662) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 9371954901322555981888) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1153040265150922822) (lf 1990891) (lf 1990891)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 7527055287578597376016) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323533) (lf 1130517866820010022) (lf 130306155323533) (lf 130306155323533)) (lf 139104396091621)) (node (node (lf 112711552868493) (lf 878287698908119056) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 112162400469046) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 1130538762775740532) (lf 46734814781461) (lf 46734814781461)) (lf 16443662515)) (node (node (lf 10182981059645553156100) (lf 819740898585133084) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685058205) (lf 8265006130714777223212) (lf 12685058205) (lf 12685058205)) (node (lf 137453719142602) (lf 8781587017975575740452) (lf 137453719142602) (lf 137453719142602)) (lf 14020088513050138345532)) (node (node (lf 1368103) (lf 918844280247222339) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1130480481410842632) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 9076861061328427384936) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 1974445) (lf 94568469331996) (lf 1974445) (lf 1974445)) (node (lf 16040681671) (lf 1130538758749208632) (lf 16040681671) (lf 16040681671)) (lf 13503584177088541573222)) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 13422461000) (lf 1515577) (lf 1515577)) (node (lf 103367511405016791359471638) (lf 1153029265873731592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1135041812513980596)) (node (node (lf 12282159239) (lf 1134992876326379548) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 1144009971320127534) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9076734934150581715000) (lf 14832738461) (lf 14832738461)) (lf 14093884496544902398014)) (node (node (lf 12416508041) (lf 1080976068271767619) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 140754333794312) (lf 114912455614661) (lf 114912455614661)) (lf 7986864231) (lf 3260711)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 1144037461594194016) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 1130512368053829652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7047258185)) (node (node (lf 9731907717) (lf 3457393) (lf 9731907717) (lf 9731907717)) (node (lf 64324987412517) (lf 117659287601196) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716473473078755400) (lf 1130537660177088582) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1657386792662171752)) (node (node (lf 5435957261) (lf 13422362691) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558540946620442) (lf 139652339056726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401685) (lf 8707800028486463782924) (lf 5973401685) (lf 5973401685)) (lf 1144050111280234678)) (node (node (lf 1556630) (lf 819750800632234030) (lf 1556630) (lf 1556630)) (node (lf 1663171) (lf 7527172407557188288576) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 1153035866970128452) (lf 827459) (lf 827459)) (lf 1157564759124345024))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9664364560) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 1130512369127571492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943787)) (node (node (lf 42334217707533) (lf 3539325) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 1130537662458789992) (lf 123709085556881) (lf 123709085556881)) (lf 16175177937)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 7896071240443822080028) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 9076861015148939018260) (lf 761931) (lf 761931)) (lf 1693417238545760312)) (node (node (lf 1351717) (lf 918839882200670272) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 9298167929425630068808) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 9076843033735778336848) (lf 1990819) (lf 1990819)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 810727103401459728) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 1130534359494672422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104396091565)) (node (node (lf 112711552966797) (lf 864770297789153296) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669491) (lf 131953610063926) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 6789032397843495747592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9224480056519836713138)) (node (node (lf 85771907383428) (lf 900805692213452828) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091037) (lf 8264952088618760306734) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 9076861023945032040484) (lf 8389402717) (lf 8389402717)) (lf 141304224653533)) (node (node (lf 10847144912193109418018) (lf 1080973872671359048) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1153055660864077932) (lf 15638241445) (lf 15638241445)) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 1974465) (lf 105563585773596) (lf 1974465) (lf 1974465)) (node (lf 130855844004038) (lf 936856480001851419) (lf 130855844004038) (lf 130855844004038)) (lf 140203907735787)) (node (node (lf 1187983) (lf 1144021517400522768) (lf 1187983) (lf 1187983)) (node (lf 4362543157) (lf 138551887888456) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415315) (lf 9002902895471056437256) (lf 135804250415315) (lf 135804250415315)) (lf 2023543)) (node (node (lf 963870385950048390) (lf 1144021518205829148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 9371954891426951331886) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 9076861034940148318264) (lf 8523620447) (lf 8523620447)) (lf 1153061709118619886)) (node (node (lf 1908901) (lf 1135019269370642508) (lf 1908901) (lf 1908901)) (node (lf 119311039013063) (lf 1130522263121756172) (lf 119311039013063) (lf 119311039013063)) (lf 7986798631) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 1135039060579942512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679563) (lf 140754333892628) (lf 1679563) (lf 1679563)) (lf 16175145189)) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 33538661720085) (lf 139649520484396) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206733) (lf 1130531063778312272) (lf 15101206733) (lf 15101206733)) (lf 132507192107241)) (node (node (lf 9731956877) (lf 13691805772) (lf 9731956877) (lf 9731956877)) (node (lf 2056381) (lf 138554572243056) (lf 2056381) (lf 2056381)) (node (lf 6510288981) (lf 9076861010750892507148) (lf 6510288981) (lf 6510288981)) (lf 7986913385)) (node (node (lf 6509797393) (lf 1080959575597277230) (lf 6509797393) (lf 6509797393)) (node (lf 97926681079912863791333380) (lf 8855337980866691924032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1153040265016705092) (lf 1925349) (lf 1925349)) (lf 1157563658807279808))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585063) (lf 138548129792016) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114897932) (lf 1130533259848810532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68726792478765)) (node (node (lf 86321394720907) (lf 3441023) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 12080283700) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 1108015258624950299) (lf 132505178546321) (lf 132505178546321)) (lf 17248952529)) (node (node (lf 14161207443) (lf 17046986878) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 918820091528314908) (lf 4094009373) (lf 4094009373)) (node (lf 778267) (lf 7674593222366639472676) (lf 778267) (lf 778267)) (lf 2072827)) (node (node (lf 88255274414894044026257412) (lf 1008911880586788928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 1135019264605585484) (lf 14430036103) (lf 14430036103)) (node (lf 7852597349) (lf 1153051260938453072) (lf 7852597349) (lf 7852597349)) (lf 3260681))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 11745468561) (lf 8855256889685120040976) (lf 11745468561) (lf 11745468561)) (node (lf 8707854107422429315212) (lf 1130511270958104632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8855504637150434525356)) (node (node (lf 7527046286980976582794) (lf 900827137522073616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135801968418967) (lf 112163071557696) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400518164) (lf 7305658325498614562824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8389566549)) (node (node (lf 98966516703364) (lf 85767544659996) (lf 98966516703364) (lf 98966516703364)) (node (lf 4362592303) (lf 7896026214343152943150) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 8707800042780114944038) (lf 6241820701) (lf 6241820701)) (lf 9445872513900345131196)) (node (node (lf 12282290311) (lf 1135017065582231619) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745221) (lf 1130517864806744072) (lf 57730333745221) (lf 57730333745221)) (lf 16443547845) (lf 3244321))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 117658213859356) (lf 3691421747) (lf 3691421747)) (node (lf 130855441318030) (lf 1130531062973005892) (lf 130855441318030) (lf 130855441318030)) (lf 17114734831)) (node (node (lf 11745222791) (lf 11544059948) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 123158993305676) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415255) (lf 8560262102494514708488) (lf 135804250415255) (lf 135804250415255)) (lf 8523800663)) (node (node (lf 33537050976269) (lf 864785690951942188) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575929) (lf 9298077846437966217268) (lf 4362575929) (lf 4362575929)) (node (lf 6510338129) (lf 1153055657374416952) (lf 6510338129) (lf 6510338129)) (lf 1148555360443678910)) (node (node (lf 1908873) (lf 131948912214083) (lf 1908873) (lf 1908873)) (node (lf 119310502125705) (lf 1130538755796418572) (lf 119310502125705) (lf 119310502125705)) (lf 15638257863) (lf 3522861)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 15906218155) (lf 85771570872336) (lf 15906218155) (lf 15906218155)) (node (lf 1663115) (lf 1130522263792844822) (lf 1663115) (lf 1663115)) (lf 1925227)) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 109962840309806) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948553) (lf 1130531064315183192) (lf 16174948553) (lf 16174948553)) (lf 132507192074449)) (node (node (lf 14026940559) (lf 14362632278) (lf 14026940559) (lf 14026940559)) (node (lf 1466539) (lf 8264916049926136627228) (lf 1466539) (lf 1466539)) (node (lf 123159866687688) (lf 7674584203072756809742) (lf 123159866687688) (lf 123159866687688)) (lf 7986683961)) (node (node (lf 158336117080080) (lf 107214463991860) (lf 158336117080080) (lf 158336117080080)) (node (lf 918844288368394372) (lf 9298077853035035983936) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925351) (lf 8707800060372300988486) (lf 1925351) (lf 1925351)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 11142328842320922066958) (lf 6641602564839673528336) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 112713566560397) (lf 140754334023716) (lf 112713566560397) (lf 112713566560397)) (lf 68726792233005)) (node (node (lf 86321394720901) (lf 10939924496) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424767508503) (lf 138550545711156) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 1130537662861443182) (lf 5839167571) (lf 5839167571)) (lf 7986896947)) (node (node (lf 29139004465171) (lf 774704902311346204) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559213) (lf 7527082324569524437036) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 7674737337554715590692) (lf 2056413) (lf 2056413)) (lf 2072701)) (node (node (lf 15369412773) (lf 1080969471201927232) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964805) (lf 9298240000213807661152) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1153051261475323992) (lf 7315693637) (lf 7315693637)) (lf 3162383))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 1974447) (lf 8265006115321614434320) (lf 1974447) (lf 1974447)) (node (lf 14027415695) (lf 1130531062167699512) (lf 14027415695) (lf 14027415695)) (lf 1957999)) (node (node (lf 9961448974183116652550) (lf 79170474893328) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925158) (lf 131954281152576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 7674728314962298044424) (lf 65426780905495) (lf 65426780905495)) (lf 68727329169461)) (node (node (lf 10256777044238822162438) (lf 1080953531236483100) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 8265006131814288850990) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 1153029269094957112) (lf 15101305037) (lf 15101305037)) (lf 2089087)) (node (node (lf 1368229) (lf 112155823800387) (lf 1368229) (lf 1368229)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (lf 1892455) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 139648446742556) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 140750642249755) (lf 44535388905489) (lf 44535388905489)) (lf 17114718439)) (node (node (lf 1187857) (lf 13087653934) (lf 1187857) (lf 1187857)) (node (lf 499763) (lf 14362001492) (lf 499763) (lf 499763)) (node (lf 1108004270019068102) (lf 9076861008551869251592) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 69826975031351)) (node (node (lf 103364630315148) (lf 963864884029186092) (lf 103364630315148) (lf 103364630315148)) (node (lf 17248559289) (lf 7896107283534492270646) (lf 17248559289) (lf 17248559289)) (node (lf 141302345474265) (lf 8560181070686570725444) (lf 141302345474265) (lf 141302345474265)) (lf 141304358904033)) (node (node (lf 7181017131) (lf 1008923970718318659) (lf 7181017131) (lf 7181017131)) (node (lf 128107668906181) (lf 1130511268139532302) (lf 128107668906181) (lf 128107668906181)) (lf 16040911015) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 1080987063388209219) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 1130493676355878932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1908841)) (node (node (lf 1188989884648439812) (lf 3375473) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339638579237) (lf 109962706092076) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750363153) (lf 1130531063107223622) (lf 53331750363153) (lf 53331750363153)) (lf 62129856946281)) (node (node (lf 5435957263) (lf 12886237248) (lf 5435957263) (lf 5435957263)) (node (lf 516123) (lf 123159664394326) (lf 516123) (lf 516123)) (node (lf 1777753) (lf 8707691942095406694412) (lf 1777753) (lf 1777753)) (lf 140204310192311)) (node (node (lf 12819030159) (lf 1135001672419401772) (lf 12819030159) (lf 12819030159)) (node (lf 680003) (lf 8855446061760190873654) (lf 680003) (lf 680003)) (node (lf 140752589652176) (lf 8560226106682844512324) (lf 140752589652176) (lf 140752589652176)) (lf 141304224555201))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 12684992653) (lf 105562780467216) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 1130494776941264932) (lf 44535388872717) (lf 44535388872717)) (lf 15906726091)) (node (node (lf 24740957888523) (lf 3441021) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322458773) (lf 131953073193006) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 140754334449752) (lf 123709085556937) (lf 123709085556937)) (lf 141303419347177)) (node (node (lf 936828446616682632) (lf 15033983072) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362575925) (lf 7084369465202851627036) (lf 4362575925) (lf 4362575925)) (node (lf 15034163400) (lf 9002839851673342902292) (lf 15034163400) (lf 15034163400)) (lf 1693418338862825528)) (node (node (lf 1368227) (lf 1144014371850010678) (lf 1368227) (lf 1368227)) (node (lf 12027664485213765386246) (lf 1008916274136907848) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925315) (lf 9076861042636729712710) (lf 1925315) (lf 1925315)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 8264925050528321617936) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 1130522264866586662) (lf 130306960629957) (lf 130306960629957)) (lf 132507057823949)) (node (node (lf 95118293049477) (lf 878296495001272336) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407855654) (lf 12214501430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610181) (lf 140754334679156) (lf 64327403610181) (lf 64327403610181)) (lf 16577880275)) (node (node (lf 99516339626131) (lf 864780749122306076) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091061) (lf 9371846803936382615596) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 9002947946860493013028) (lf 1810525) (lf 1810525)) (lf 114852565098911132447113276)) (node (node (lf 30239724199943) (lf 918844288233209928) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453641) (lf 1130481580922486792) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 9076870070726705397868) (lf 15906709733) (lf 15906709733)) (lf 3162391))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (node (lf 16174817453) (lf 95667980976156) (lf 16174817453) (lf 16174817453)) (node (lf 13624729743) (lf 140754334187576) (lf 13624729743) (lf 13624729743)) (lf 110621361578709332567834670)) (node (node (lf 9731956871) (lf 1134986279256612880) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 117661166649416) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 7674737322161552801800) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 138554908754100)) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 9371909855430677545006) (lf 1564855) (lf 1564855)) (node (lf 16980353181) (lf 1153035866164822072) (lf 16980353181) (lf 16980353181)) (lf 14093884496544365527102)) (node (node (lf 15637880999) (lf 1080976073842098252) (lf 15637880999) (lf 15637880999)) (node (lf 119310502125765) (lf 1130494775330652172) (lf 119310502125765) (lf 119310502125765)) (lf 7449927751) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 1144037459110920259) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769480) (lf 1130531059751780372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7584161865)) (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226405969936) (lf 1130538759688732742) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1657386792662171728)) (node (node (lf 5435957257) (lf 13423370312) (lf 5435957257) (lf 5435957257)) (node (lf 1564861) (lf 131956428636256) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 1153035863212032012) (lf 6510288983) (lf 6510288983)) (lf 1112522164304265398)) (node (node (lf 1556622) (lf 864786796906020910) (lf 1556622) (lf 1556622)) (node (lf 1728707) (lf 900825484228100160) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 8560262135479863541828) (lf 827427) (lf 827427)) (lf 1157564759124213952))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 117657408552976) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 1130517866685792292) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9224444023324234301610)) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 105565196386356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579089) (lf 1130538761970434152) (lf 132505178579089) (lf 132505178579089)) (lf 141303419314385)) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 8265006121918684200988) (lf 4094074925) (lf 4094074925)) (node (lf 761883) (lf 7674584207470803320854) (lf 761883) (lf 761883)) (lf 2056315)) (node (node (lf 10773132750418740527108) (lf 105564055699520) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503794375) (lf 9298239987019668127816) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 1153049061915164752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 9297969740255699828752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1130537658029604902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127393965)) (node (node (lf 6346382602072256233604) (lf 878307490117713936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669479) (lf 138550679928886) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 6124994647185017716744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007157)) (node (node (lf 98966516703378) (lf 900827138327379996) (lf 98966516703378) (lf 98966516703378)) (node (lf 9298023808193998979228) (lf 9371756733043346669614) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321693) (lf 1153051257985663012) (lf 6510321693) (lf 6510321693)) (lf 141304224653501)) (node (node (lf 10847144907794593103878) (lf 1080973869248479299) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 1130504670667014152) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 1153056760375722092) (lf 16443613413) (lf 16443613413)) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 1974417) (lf 109961632350236) (lf 1974417) (lf 1974417)) (node (lf 114362766901390) (lf 1130517868833275972) (lf 114362766901390) (lf 114362766901390)) (lf 16175194347)) (node (node (lf 11745222795) (lf 10940022812) (lf 11745222795) (lf 11745222795)) (node (lf 1405158271937331252) (lf 139651399532616) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441748119) (lf 1153030365385375752) (lf 119311441748119) (lf 119311441748119)) (lf 8523800691)) (node (node (lf 237595) (lf 783720904101576748) (lf 237595) (lf 237595)) (node (lf 2089151) (lf 7379517383576880857140) (lf 2089151) (lf 2089151)) (node (lf 8523604055) (lf 1153051259327840312) (lf 8523604055) (lf 8523604055)) (lf 9445881521099734106302)) (node (node (lf 12416491657) (lf 1144026463994478659) (lf 12416491657) (lf 12416491657)) (node (lf 128107132035271) (lf 1130531059214909452) (lf 128107132035271) (lf 128107132035271)) (lf 6912794663) (lf 3440941)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059404) (lf 1144046255204073539) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 1130494776001740822) (lf 15772262603) (lf 15772262603)) (lf 15638241481)) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 98967723868206) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 1130537660848177232) (lf 16174948557) (lf 16174948557)) (lf 141303419363565)) (node (node (lf 114908697059469) (lf 1335380) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564851) (lf 139654083887216) (lf 1564851) (lf 1564851)) (node (lf 5973385289) (lf 1153051256375050252) (lf 5973385289) (lf 5973385289)) (lf 7986913337)) (node (node (lf 6510092317) (lf 1135002771931029550) (lf 6510092317) (lf 6510092317)) (node (lf 97926681115941660810297348) (lf 9298059838636526469184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 9076861041537218084932) (lf 1990885) (lf 1990885)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 139647641436176) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 1130534359360454692) (lf 114912724082885) (lf 114912724082885)) (lf 68727060930637)) (node (node (lf 112709673787531) (lf 3473791) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 117659824472116) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353681) (lf 1108015258960576620) (lf 132506252353681) (lf 132506252353681)) (lf 9445818464107210014928)) (node (node (lf 14161436819) (lf 17046683715) (lf 14161436819) (lf 14161436819)) (node (lf 8389107757) (lf 8855446047466539712540) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 7674674287159932289060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089211)) (node (node (lf 12148121765) (lf 1008911876090257472) (lf 12148121765) (lf 12148121765)) (node (lf 8486466154191170060422) (lf 1080987063388209236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 8707908156658962727000) (lf 7047258181) (lf 7047258181)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 16174669997) (lf 9297978747454954586128) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898083468) (lf 1130512370469748792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368015970476)) (node (node (lf 7527046286980775231620) (lf 918813493921603600) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505322663) (lf 12885590080) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 7674674271766769500168) (lf 1761367) (lf 1761367)) (lf 8389566517)) (node (node (lf 1237015) (lf 107212853379100) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 8264961095818015064110) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 9076861025044543668262) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345000124)) (node (node (lf 15503515783) (lf 1135017070347386952) (lf 15503515783) (lf 15503515783)) (node (lf 48933166948361) (lf 1130522262853320712) (lf 48933166948361) (lf 48933166948361)) (lf 16443547813) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 3691405331) (lf 123155772080156) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 1130534361507938372) (lf 1712209) (lf 1712209)) (lf 140203907735727)) (node (node (lf 1171591) (lf 11543273516) (lf 1171591) (lf 1171591)) (node (lf 12953526453) (lf 131955086458956) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 8707836055084459556872) (lf 135804116164807) (lf 135804116164807)) (lf 8523800631)) (node (node (lf 85837127663780156267462668) (lf 900827139401121836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702584) (lf 9298239976024551850036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510288977) (lf 1153056756886061112) (lf 6510288977) (lf 6510288977)) (lf 141304359002353)) (node (node (lf 1044936279761125512) (lf 138546787287107) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311039013061) (lf 1130493675953225742) (lf 119311039013061) (lf 119311039013061)) (lf 15638257831) (lf 3359023)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 94567664025616) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1130531059885998102) (lf 1679437) (lf 1679437)) (lf 7449976939)) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 112161863598126) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027399313) (lf 1130533263338471512) (lf 14027399313) (lf 14027399313)) (lf 16175194345)) (node (node (lf 9731940489) (lf 14362001475) (lf 9731940489) (lf 9731940489)) (node (lf 2056371) (lf 7084333436405832597532) (lf 2056371) (lf 2056371)) (node (lf 123159866687688) (lf 1153022669206519822) (lf 123159866687688) (lf 123159866687688)) (lf 7852597337)) (node (node (lf 158336117374992) (lf 963869282075697204) (lf 158336117374992) (lf 158336117374992)) (node (lf 8412634141899923931268) (lf 8265105220901695832128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 1153035867104346182) (lf 1990887) (lf 1990887)) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3440973) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 6715389541134645952528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510062301381) (lf 1130504672680280102) (lf 121510062301381) (lf 121510062301381)) (lf 139104396091627)) (node (node (lf 112709673787525) (lf 9664225296) (lf 112709673787525) (lf 112709673787525)) (node (lf 30239992635415) (lf 139650057355316) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 1130538762373087342) (lf 16309215443) (lf 16309215443)) (lf 111830139851395719213236274)) (node (node (lf 46732801122323) (lf 783715955829489692) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559197) (lf 8855247897879028072492) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 7969930278730879074340) (lf 1728715) (lf 1728715)) (lf 14020088513050675347548)) (node (node (lf 15369281669) (lf 1135012670153392192) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 9372081019704308629600) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1153052360986968152) (lf 7315693605) (lf 7315693605)) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3440987) (lf 4764803079) (lf 4764803079)) (node (lf 16174669969) (lf 9298023783451228373008) (lf 16174669969) (lf 16174669969)) (node (lf 16040730823) (lf 1130533261190987832) (lf 16040730823) (lf 16040730823)) (lf 62129856929839)) (node (node (lf 1215980696489771014) (lf 107212048072720) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9076653869361651925142) (lf 138551351017536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 7969876220142187741192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104664576181)) (node (node (lf 12282159251) (lf 1080949679992627228) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 900815588623450158) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 1153030368606601272) (lf 16980386013) (lf 16980386013)) (lf 69826975227967)) (node (node (lf 1515687) (lf 963882476215304259) (lf 1515687) (lf 1515687)) (node (lf 57729796874249) (lf 1130537656016338952) (lf 57729796874249) (lf 57729796874249)) (lf 7449944167) (lf 3162407))) (node (node (node (lf 1122313) (lf 3359083) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 140754334285892) (lf 62128917192781) (lf 62128917192781)) (lf 16040911023)) (node (node (lf 9346855575561) (lf 12080930868) (lf 9346855575561) (lf 9346855575561)) (node (lf 499755) (lf 15033172052) (lf 499755) (lf 499755)) (node (lf 972895731106496662) (lf 1153051256106614792) (lf 972895731106496662) (lf 972895731106496662)) (lf 140204310421719)) (node (node (lf 120956816359564) (lf 1008900880973979692) (lf 120956816359564) (lf 120956816359564)) (node (lf 1153027620231151800) (lf 9298059833138968330294) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474257) (lf 9002902928456405270596) (lf 141302345474257) (lf 141302345474257)) (lf 141304358904001)) (node (node (lf 7181033515) (lf 1080981565829988419) (lf 7181033515) (lf 7181033515)) (node (lf 119310502109321) (lf 1130512367651176462) (lf 119310502109321) (lf 119310502109321)) (lf 16577781959) (lf 3424565))))) (node (node (node (node (node (lf 548871) (lf 3277113) (lf 548871) (lf 548871)) (node (lf 8633859947400709554314) (lf 1080987068958376032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7969930299079227113608) (lf 1130494775867523092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7047274569)) (node (node (lf 1188989885118226438) (lf 3408241) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 64325255864371) (lf 112161729380396) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843385361) (lf 1130533262130511942) (lf 62127843385361) (lf 62127843385361)) (lf 62129856913489)) (node (node (lf 1140957193) (lf 12885450816) (lf 1140957193) (lf 1140957193)) (node (lf 417835) (lf 131955757547606) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 1153022669072302092) (lf 53332287348821) (lf 53332287348821)) (lf 1144050111280365782)) (node (node (lf 12751913102) (lf 1135014320024813612) (lf 12751913102) (lf 12751913102)) (node (lf 1614019) (lf 9298167919530025418806) (lf 1614019) (lf 1614019)) (node (lf 140752589619408) (lf 8707800059272789360708) (lf 140752589619408) (lf 140752589619408)) (lf 141303419248833))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 109960827043856) (lf 15906218125) (lf 15906218125)) (node (lf 59928551661581) (lf 1130504672546062372) (lf 59928551661581) (lf 59928551661581)) (lf 15906726059)) (node (node (lf 24740957921293) (lf 3473789) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936804533563976614036) (lf 138550143057966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132505178579145) (lf 1130533264412213352) (lf 132505178579145) (lf 132505178579145)) (lf 16175177961)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 8264961085922410414108) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 8707800032884510294036) (lf 778333) (lf 778333)) (lf 1693418338862694456)) (node (node (lf 1400995) (lf 900825483422752832) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 1135017065582329928) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 8560262142076933308496) (lf 1925283) (lf 1925283)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 8855220860888101011472) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 1130531060959739942) (lf 121509793800333) (lf 121509793800333)) (lf 132507057823917)) (node (node (lf 112710479093893) (lf 878301992559493136) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 140753998102555) (lf 48933972254741) (lf 48933972254741)) (lf 16577880243)) (node (node (lf 99516339626117) (lf 864776894858919964) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 9298167914032467279916) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 9076734923155465437220) (lf 6510321749) (lf 6510321749)) (lf 141304224719085)) (node (node (lf 56628540203047) (lf 109964249694280) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745223) (lf 1130485978969063432) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 1153052362329145452) (lf 16443580645) (lf 16443580645)) (lf 3277079))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 16174653585) (lf 98966515908636) (lf 16174653585) (lf 16174653585)) (node (lf 16040681615) (lf 891820483057057819) (lf 16040681615) (lf 16040681615)) (lf 13503521126143666995246)) (node (node (lf 9731956871) (lf 1135014318145765392) (lf 9731956871) (lf 9731956871)) (node (lf 3825655861) (lf 123158724870216) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 7969885227341442498568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 134706416615604)) (node (node (lf 14429905047) (lf 1144003926019784732) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 8855446057362144362542) (lf 17114325175) (lf 17114325175)) (node (lf 1135030266232406172) (lf 8707836081472738623544) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 141304358953199)) (node (node (lf 1515685) (lf 1135019267223158860) (lf 1515685) (lf 1515685)) (node (lf 128106595147973) (lf 1130504670935449612) (lf 128106595147973) (lf 128106595147973)) (lf 7449927719) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 1130537656821645332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13282160193960349040712)) (node (node (lf 13490069641) (lf 3506545) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864357) (lf 131952938975276) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078722576) (lf 140754334302278) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1657386792662138960)) (node (node (lf 10035389073414974177288) (lf 13691543628) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1548467) (lf 138553498501216) (lf 1548467) (lf 1548467)) (node (lf 5973401673) (lf 8707836057283482812428) (lf 5973401673) (lf 5973401673)) (lf 1144050110474928310)) (node (node (lf 12751913102) (lf 864786790463569966) (lf 12751913102) (lf 12751913102)) (node (lf 1613893) (lf 7896107289032050409536) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 9002983993249698086980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9482770506746634698944))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 123154966773776) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 1130522264732368932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1941613)) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857884217955877012) (lf 109963242962996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353737) (lf 140754334580840) (lf 132506252353737) (lf 132506252353737)) (lf 17248952553)) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 8855301932278463594524) (lf 4094074909) (lf 4094074909)) (node (lf 778323) (lf 7305658333195195957270) (lf 778323) (lf 778323)) (lf 1024123)) (node (node (lf 10773348923200854310916) (lf 105558753960000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512007) (lf 9372026963314640552008) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 9003074071839315427408) (lf 1876069) (lf 1876069)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 1433773) (lf 7379517363785671557136) (lf 1433773) (lf 1433773)) (node (lf 8707800064226900869260) (lf 1130538757541249062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007368016167116)) (node (node (lf 7526974222789667537028) (lf 900809545336029200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669463) (lf 139650191573046) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 7305586267904576503816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679221)) (node (node (lf 98966046916740) (lf 918823944650850332) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 7527091332868290822190) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1153022670817132582) (lf 6241820749) (lf 6241820749)) (lf 139104664527037)) (node (node (lf 10847144912192639614982) (lf 1080973874818842696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 1130511267736879112) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1153056760509939822) (lf 15906676933) (lf 15906676933)) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475363537040) (lf 112160655638556) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 130855844003982) (lf 972885277557686299) (lf 130855844003982) (lf 130855844003982)) (lf 140203907735783)) (node (node (lf 1171595) (lf 10469531676) (lf 1171595) (lf 1171595)) (node (lf 106115288719541) (lf 13690896460) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 7969930263337716285448) (lf 135804250415303) (lf 135804250415303)) (lf 7986896983)) (node (node (lf 1286173) (lf 810742501865848876) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 9076870042139403075640) (lf 1843297) (lf 1843297)) (lf 1153061709118619838)) (node (node (lf 1515657) (lf 117653516222531) (lf 1515657) (lf 1515657)) (node (lf 114912455614601) (lf 1130533258238197772) (lf 114912455614601) (lf 114912455614601)) (lf 16040927463) (lf 3457325)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856010252) (lf 1144052854756982908) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758980235) (lf 1130504671606538262) (lf 13758980235) (lf 13758980235)) (lf 16175145161)) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 100067235512366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432081) (lf 1130538760359821392) (lf 14027432081) (lf 14027432081)) (lf 16175194349)) (node (node (lf 9731956873) (lf 688195) (lf 9731956873) (lf 9731956873)) (node (lf 1564843) (lf 139654889193596) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 1153055654421626892) (lf 6510288969) (lf 6510288969)) (lf 7986815065)) (node (node (lf 6510092305) (lf 864790088998453300) (lf 6510092305) (lf 6510092305)) (node (lf 112713432342661) (lf 9371846814931498893376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 7969930297422576746566) (lf 1876163) (lf 1876163)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 6420169578360718196752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082829) (lf 1130537657895387172) (lf 114912724082829) (lf 114912724082829)) (lf 68727060930605)) (node (node (lf 95118293049483) (lf 3506559) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 123157382692916) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609772716176) (lf 1130538762238869612) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1990771)) (node (node (lf 945853788350218387) (lf 17047249022) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389107741) (lf 9298167905236374257692) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 1153022670682914852) (lf 1810643) (lf 1810643)) (lf 2056435)) (node (node (lf 15369347237) (lf 1008913531800387648) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 9298167937122211463254) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 9003074076237361938520) (lf 7047258149) (lf 7047258149)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 1581231) (lf 9371765723749927010320) (lf 1581231) (lf 1581231)) (node (lf 14027415751) (lf 1130517868027969592) (lf 14027415751) (lf 14027415751)) (lf 9298226494919463764140)) (node (node (lf 7527046286980976582788) (lf 918841536031588368) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135801968320663) (lf 117660629778496) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 1153022668803866632) (lf 65426915254343) (lf 65426915254343)) (lf 7852564533)) (node (node (lf 1252030384766599174) (lf 963856087936163868) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4228309039) (lf 9371765740242601426990) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1153051258119880742) (lf 6241755165) (lf 6241755165)) (lf 9445872513899808129212)) (node (node (lf 100617059360903) (lf 1144024264971190339) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (lf 15369543845) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 7717969971) (lf 131951865233436) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 1130537660042870852) (lf 53331750395977) (lf 53331750395977)) (lf 16175194287)) (node (node (lf 11745222791) (lf 11678277678) (lf 11745222791) (lf 11745222791)) (node (lf 105565532897460) (lf 138552156323916) (lf 105565532897460) (lf 105565532897460)) (node (lf 118211661586583) (lf 9002983960264349253640) (lf 118211661586583) (lf 118211661586583)) (lf 7986667575)) (node (node (lf 103914386137229) (lf 918828892922937388) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559295) (lf 7379562420672666271798) (lf 17248559295) (lf 17248559295)) (node (lf 12986944728738600517712) (lf 7674737355146901635140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002337)) (node (node (lf 1400875) (lf 139648916504660) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1130494775464869902) (lf 128107132035269) (lf 128107132035269)) (lf 16577847527) (lf 3408175)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 95667175669776) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 1130537656955863062) (lf 44535388921925) (lf 44535388921925)) (lf 7449960491)) (node (node (lf 909820592747806859) (lf 3375485) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103916265447573) (lf 11677630510) (lf 103916265447573) (lf 103916265447573)) (node (lf 16175079633) (lf 1130534362850115672) (lf 16175079633) (lf 16175079633)) (lf 141303419363537)) (node (node (lf 114908697043081) (lf 14362894422) (lf 114908697043081) (lf 114908697043081)) (node (lf 2056363) (lf 7527055294175667142684) (lf 2056363) (lf 2056363)) (node (lf 15034163414) (lf 9076861011850404134926) (lf 15034163414) (lf 15034163414)) (lf 7852597305)) (node (node (lf 303139) (lf 900819991971561526) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 8855446067257749012544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 8560262136579375169606) (lf 1892547) (lf 1892547)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 8264916043329066860560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323589) (lf 1130511269750145062) (lf 130306155323589) (lf 130306155323589)) (lf 132507057873101)) (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258023) (lf 105565330604086) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134419) (lf 140753461166107) (lf 14430134419) (lf 14430134419)) (lf 16577896691)) (node (node (lf 46732801187861) (lf 783712101566103580) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 8560226089090658467876) (lf 2056403) (lf 2056403)) (lf 14020088513050675347516)) (node (node (lf 99517413499013) (lf 1135012667535679552) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 137997836312584) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1153055659521900632) (lf 7852564549) (lf 7852564549)) (lf 3457297))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 1581229) (lf 1134986279256752144) (lf 1581229) (lf 1581229)) (node (lf 14027382927) (lf 1130534360702631992) (lf 14027382927) (lf 14027382927)) (lf 69826572574767)) (node (node (lf 9961448974183116652550) (lf 1080943082922860560) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076626847213796245654) (lf 139650862661696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 8560172030501967134728) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139104664461493)) (node (node (lf 14429642899) (lf 1080971123422527516) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 8855337970971087274030) (lf 1581247) (lf 1581247)) (node (lf 15101304989) (lf 8707800052675719594040) (lf 15101304989) (lf 15101304989)) (lf 14093884496544902529118)) (node (node (lf 1368201) (lf 1008918473160097859) (lf 1368201) (lf 1368201)) (node (lf 57730333745161) (lf 1130538755527983112) (lf 57730333745161) (lf 57730333745161)) (lf 7047274567) (lf 3211559))) (node (node (node (lf 1188959098322862084) (lf 3162479) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 1130517868967493702) (lf 53331750395921) (lf 53331750395921)) (lf 17114718383)) (node (node (lf 1140973581) (lf 12080144436) (lf 1140973581) (lf 1140973581)) (node (lf 499739) (lf 16107044948) (lf 499739) (lf 499739)) (node (lf 1108004270019068054) (lf 9002677717688710758412) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 140204310421687)) (node (node (lf 120958896808084) (lf 1080958479508570156) (lf 120958896808084) (lf 120958896808084)) (node (lf 565315) (lf 9371846809433940754486) (lf 565315) (lf 565315)) (node (lf 141302345441489) (lf 9076689904751377694788) (lf 141302345441489) (lf 141302345441489)) (lf 141304358772929)) (node (node (lf 11745468587) (lf 1135024762163740739) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 1130522263255973902) (lf 128107668971721) (lf 128107668971721)) (lf 16577781927) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p29314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d8e35f85d30b593d8626383949ebf14941d5851e9ebb174c7584f5b870e37b27acc05902b600140424f5785863cea7aac7230e3a34d41518d449ea700cc0178d009ea30e041d48159061e20b27a7c5e909b60ea27a6c8791e9702147a4c85f0f690b862fe806f07690b7e16f831505c13d1e02081111e193a0e0cf8e829e77068479d4f4582d6004c075809081b7036c7a1c7e11e83224c3de4f3f89e20ed279ec1a1039a3b3c0424f3b8bc2018c0e74f39834204a415b81cf02b63cde3f1830f91021f1a158c4a10b010ab6158830f05593cd61d584fa9e67127c2c24e4186d63902798c3f70b9218626f8c53b06ce1dba374c41308d91b9637485950dc9196601080b91be1195632c85930ca93cbe2ae84af1e5b1e042c24f2b8e5e1554055852b0c760854794c8a70fdf22343f747f3903a1fca450c6d50e7e228445388a3111a221c3f7868d02160852793c8731136209c76d4f258bae0702791c6230d013c8604b80cc9e3f1afc3714f1d861a063278dc15d02620abc17b41d986ca0da40ec4f19870e175c0e08145005602e41d04f1786c60b6278ac5910b261a02789c35f0319379611e87311bc93c462898a709e1f204443d47d783420e9c414882f113a217c3eb87e503620b9c0e747978f2e21ca6a8c5df0bc235420d7c19f006e083c0d74f0d812e0342785c7350e661e32784c09703191c3e35f86e68e171c2c2ce870e9e0f0694782c5ff03b13c0e2ad85809e0314e42354eff8256062a77ec55f0b013bee45c880f861620744074ef9858e22cc401c89910053bde37b86f3159d3bd62fb87670e113bce1c385d30741382e70585429c870da47214ef18e121c1c16b84fc9ddf2c3c55b86db15f939e673c8197032629aa776c097019d08060d3820100553bae3b387909dd30e9c773cebf010d3b9602e8ec09dc70ae40e74ee18f5a1e5e3cb8edf904e0e9a76ec01d0b593b6e2f683a787020e9a3b4c3870731091e12387690d013b661c0806707513b5e13c83209dab01440a54ed383420b0c03f8ed1839e3b3e6f487ac9d9b04bc0a54ecb826613b42604ec9878a3af252fc7350a8529363d68797104e0e9a525ca5f149a1b4c5254a5f8daa1b6452f4ec78fae3b1644e87ae9d8737a44394ebd9d563af40414ec187020e9c0418ebf904e3af644d87ac915b22b445788469d770f741e18bd09d7331841468c0e9d6f132c75ac8a5109722644254ddd8e5e3772759c0f501de00aa758c38707fa3abe023839e9d5b16b439b86c50a853aae1c081a10fba209c0e786f707513aa61fd86189d4f01441cf4ea586a60dd2751c8a5112f1c9c3d1c7a3112d3a86195873e9d3f152c39e4e9d86fe0e4a74dc7d51d33226c4134e9795463a560c98a649d27067c0d74e9183222b6a39fc72f0e7d3a3e03580908e7b1cbc39e4e858e6e3a12746c37f0b6a0f3c1c94e8b88261132744c7471d0f17343704e858d82150a741c28d0b6e00ec0d847578256052a06bc36d0ee1034e069801101ad14ae19a863b0e8510ce39a83610efe1dbc2fb833f0aba1d5c3118152885b10b429584329d03151c28885769cff155431a8ddc9cfb1cd43bf8e7b86c21dc273cca7503222b6273bc5610ead054e39987550eae1afc2e685ac829b053400981529ceb01441cd479b801a1e6c3cc4437813610dc0684e739bae2182738c36b0ee539be2e483989cdb16dc0d747db87121f6a3b6c3670ed939ae27783b49cd317f435f82cf0e19399e13c82da9ccb01440a74e6385223512730c20904dd397e095816a8ee71cd43b948079102201a72dc3871cb539761c381a300a600aa72dc3a109220e7a72cc89d0f8121fe44d887e9caf395443a482390be208a72ac89d0fad394e35f870c9ca30a0c17b47db89e20fac1da479f8f3e1f6a727c55b0826124c2264e4d8ab215345a34e4b8e6a07642fd85ff0ee539260d281d8894b12942c04e478abe1f32722c5a30dc5390e07c818c9c831cd433f87709c7f069430081d88f8722043e14e3d8d7e1b8271dc7330ead38e644e882090a322bc42847eb91461faa71bcdd910c538d642888af113d215e43488569c671e8c42a4e318ac638be19e81809c5b15842294dd38ac6374a715c5651c4d1db639a876c9c53208444e88749c4f0d2c0c04e258daa0cc43a04e238c46194270dce1b0d1938862f886189c3f16443844e1d8bee1c223d0c8a10c6e1e8444386909c3722b44578884911737fc31b88a70d1a1e963d2888a9bff0ccc6ff4e199bae227a707c32f1c1d385e06381809c2b069c0d483209c27105c2a14e118e660d2432687589bdf1cbc6f74e0f8e5e156436a87408f97228c3e54e0d9bf20dd2705c1330315382640a87fb91461fea703c38b071a150a702c50b0976133a701c4bb09c1376e6ed86909c0318dc10a4dff8ab218dc3a14dfd84f207fc1a083209bf71cbc17586d506ea1cfc6fccdd9102937de26085429beb0bac55747ab8f5621442704df3944e06445364df1830205f41a1814e9bdf15643a04ded8ba60e7a6f5c7d51bd3226c3ee481b91720dd43d4c7a9103521ae3cb886b0b1d37966f287649bcf08f46f2c8b50ff322343fc4de3847a22143fac8af0fe93786095802a9bbf06e40fa4ddd8d1a1d0c6edc8871bb3228c4504dd7915e22b26eac8ad115e204a6e9c0cb0f9b0d1c0c047a78f4e1f326e8c41908d5) (ReplayFast.packedGroup 6 0x41c68045bb8e1e34ec7cc8ee71a8e078469985eb034216ec0424f9d8be60e247ce4f9987123e627cec3f11e7d3d367a680849f230e041618f4f1f363dfe7bf882e9f1b016c0424f6588920e72773c1e11a661c3c69d8f651dce3e7a7b2c3890be230b401680351ea634e42e483e7076a0e7427a84470876150a773c2411a7a016c7c880849d7b17247d84e6b89ea150a3a7c4f302d51c3e0f08d3300b607c469a8f4d0e1e34f404280050e9e0614696474f80b60adc26c815b0f8e22047b2470f83c234cc02d858d9e9a3e3c0424241871217c41f88e6a83cb17941d340099a7e0794004421b8482086c04e820683cb16342c48ebd0e1e351c0f28d3300b63e742ddc7b510be1f947d041e58e1e351c2d785bb1d7a3b9c0f28d3c8e1f16242d785bb1d7a3b9c69e858d0e9e34cc02d8f9d0f5e1ed444e885f10421f940e782b303e21c3c69a84f91da234b23a7c5bb1f4606942d785bb1d7a17cc1c48c2d0c320f9c69c85bf1a8a1afc2d686230c4e1d3c7c68e3f0e120dac7d387709f1b0b4416a83208e9f16bc3a786e09dcf17cc1f88faa9d7b34ec02e80870b123b822ddc5af0b1a16246a085bb1a723af47738d3d1f1a351c7da805b03ca34ca7dacf9d0f6a217c3f281e51a663e860e782b91f3d07960f2871b1a693e362f9838707ce0ed427c8d2d00b207846998ed11f3d3b9e1f38387073e39bc026841308a2156c2924ebd8b1234ec02e8f8d0bea17c46998d471dce3e3c75e4f8d80ba35042dd8d390b7235142d7858b0b123ed469e80870f6e204441885e91a8e1afc2c585890f6e1ed4408885f10621f941d48f8d09aa13647d08d329f6b01741c38f8f07f63aa40418e6f0f6e204441883a909aa146c2ad86af0b093ece44e886d0b1d3ebe6918fad85461b9a6a8c6af1a91002e4148eda801334fc0048d5100163e7a771c1a100b6178e2f58ee280173eb469e800b0e36351a044c6230ca5021e04380010111002e7d68d3d0be617140058d3300b63e743d7889d10423ebc69a85e31a720f9c35386189f630f9c30c400b80163eb469e8faf8b8a1c846a48fa71a893eb62f983f10b8a3eae7d186189ef70e1c7bd4fa98bda3b927d3c6bf1f4b1d1c3704fa38d4a35227d0c70d05ae34b2004cd3f1a8235440f08d3300123e7e0f88d348bc70dfc2f14f9d8712020c7ccc02d006a34e41f385c9073d178e01a83951ed2131c2f18d450546348a004c0091a7a016c0438f918f5e227441087b510be1f9402d871b0e4235246a38d450d7e171c76282b3056e1c3c27c8d2c9d8b06842f981cf0bce350c34c87670c320eac383470f8be60e241da870d07ce1afc69c86631a891bb676288208cc700d47b445e3806a3da46a285c70e1d00262f9838907e20ed427884ef1a5a351c02c8f910f5e1edc3da87ad113a204442f889b10da220c3f287c5001234cc0d085eb0586073a004c5f307120fc41da84ef1a8e13c469680090576002a004c5f307120fc41da84ef1a8e13c469684d50012002e0f28d348013016438a815b1a8a352400580090b8e186434186991a8618742f186630dda163a6a8cd3f1a7635447cc8d3e9ef701447bd4f9b834217b40e74f9980ba3e3c04187b7102220c40f08edb1a653e5e0f08d329f2b350c7c9c7671a913e460418f8f805a00d469c83870b923dee1fd839e9da3068415b8ed1010d354669d8d3d1aa234d47bd81e51a653dee7bd8d3a9aa301741c0871b0e42021c6a48d471a8a1edc3da85f10d7e204442f88310fca3e346998f8f05ae35446964f8f87021c3477a84d51a8617941d44f8d870206842f681cf07520acc26a870c9ef701747bd4ee79a7634f402e8d471dce17a27c5c82f1efe07327bdc0871e9b1edc793c81110623b6a6a8c4d9074917a61c085e909ae0ea2036cf2700da3544668806f1a760f1c7c54d5182020f2c68d80751a7501b679380551ef63344037806b00da01a469d8d2d1a66354468d8f4d1f1734f47ae8d450e3e3e0a7bdcd4100aa040468d807300ea01c46998d511a7634b476f889b10e6183c34186851a8635247b38f7a9f130db40c54f4d83420e0426c83a9105e217c3f28879039a183c11a86831e993e1e007801f1bd93d366a18f7b1a913c9e6a080551a723c9c668803507ae040468d807300ea01c46998d511a7634b47a68f7c9f0b17840428d490f6e1ed4408885f10f61f9430786830d0a3dec6a14219844a08641904f379ca63512793c05500de01ac0368d511a5a34cc79380051e6e3e0e0f78d349ecf3d9c3f34f818546053a79bc1a1056e055c79b81ce9e4f34e40378d3b00da34cc0358d2d1aa2350402a8f269eff217c3f24f27877a3c9c7bec1a1077a0dfc30786830d0a350c6a48f7b0fbe1f9c44e881110da2084418839307523d3c31884d51a8e163c2fb87670d6e1c1a7bdc1a1039e3d5c0e682b31a8e08ac2fb87671dea3de62d186809eef089c068841d089234e401a83929eeb003c00c85b11a8216d41138d3908920342774c0771a6601e469d85ed00d633441e480711a3601540808ee89ee713b42a14f719d3221ca0c2c0fb0062348c09580351a720e1c7a9802d185a040468d8097005606a40d38177030a0c820bbc22502ee3c827b7c1a10bc2163a7b6c7471ed719442d186e09ed30dfc2df84c507293d9e4088831074d3d961c0882d07493abe1c483e91d5d)) (q (ReplayFast.packedGroup 6 0xf9473a83b508923dd4036417799a200240bb805b00b2015c6998d2d1a36090c7d58f3882ef001400487b510be1f940bb8f390bfa002416a882d05660b5c6a18d330bba096e0d081ce82ef00140bb8d2c830b06842f08f6482ef1ed442f87e50f6e204443d838900121c7c38c8d451a8e35242fe86bf05aa20b41598d431e761774699807b076a0f9469c85b50c1e1a147448d40800b334469d805d0012177c1c0817709aa0ea4413889b0f5a20a444e8821030a34b469d817709aa001210dc6270435001600485df0702334402e83a9104e226c3d68085000a3d420bbcd3b04b63c1469681771a8e334402e80090bbe07746998eab11361eb440f81849e0b05dc6a38d3b04b6334402e8f911dbf07746994e638342079411a8f8a82ef34ec7ce825b19a2017400485df070230b4043808501f600b401a80311ea634e46918ee90a3e35142d98d4906f615ec0808d1b1dbe05dc04b889b103e21cc7bb860f1a821d6434186850f161d9c6a1418599a201741c08185010e02140078f371ea520b6004871f1a8a352435f82d18ece1c1a12dcd3519a2017400485df070218140fa82d109aa0ea4413889b0f5a096c69680770309096e00485df0702334402e83a9105a22043e3882711361eb4417885f10f220a444e8821034a021c0428f59005a00d47a982b3057634e479b8d471e0a096c12782450e3e350c7318d451a921a142e98f6d1a813ef607e8082830b01740c24fab80ee069416b8f0485a3002430281f51a6a334402e8f9d010e021401a8f531a723ce42ff82d105a93cde07d8cd1001200647ba8f7700d90b56004871f1e6d0b462ff80fb185a074416a82d10432002438f8d451a921afc2e987070dc21de43ba826e9f4717347d34f9d99a201743db8811106200247cac5df074d3b9e7ca80088103016469f80811dcd03c6078802a830b021c0c2808489b313641d44f958e4634d26fbc55b076a006c2098df69f1f1c7c6a24f7b89ba215629a8855113221727a7c3e51a713ce638c8d469e1f1c4c6a34eeb80e20632774c6bf1ce3174c7d64e638012183c38f85af0b6235147d18d489aa3348c69fc031010920263a3864e8fc31edc787860e8733002461687131a9235142bd85d30a86104c1cc47bd8cfe39c23ccc6ed01091a9e2ad88828cd301e47ce40099a7e07c40044667871201e427c83b48147018c79c40099a7e07cc4048d3319a2016c0518d3f0f7a01e403a8d2d1a36199c2e48d39006a00246a385eb02023b4a004c0091a7e172469c83d51a7a17146a085951a6a34b44048d33056e346c02d80a30be613bc383875b1f2a06842f382350c3a073c3cc86688ccf34d466880a30f7a01e469688091a660adc03a8d1b00b6068469f85f300120edc30c86830d3a1a9c6a18d410bce08d430e8667039d1ef669a8cd11a7e028c00487bd1a8a1c546a382411a7a0f5469c8d510f891ef60518009076e34fc2f985c71aa21862070c7e111261ef407048838826150a051c88301451eee44d87ba910707c469f40a39a76002469f80a31a7a0f2444140a39a7e028c441c1f319a11f06080807e8ccf199c3ccc7e71022220a387c5c91ef5028e69d88091a6634fc00483bf1a72172469a8f8f00ce0edc05185f11a8e178c3ee889b0f5a01fc38785b9870e01341cf40a39a76202469980a31a5a34fc00483bf1a72172469a8f8f00ce0edc30c869d0d4e350c6a0861d0b7201fc3878387009a0e7421d846a8b7317b403381a107021ebc3da889d10be21b43f285e31f36351c15984f30e1a1adc35f858f0b723512051cd3f00120efc69c85c9070e34d47c785ed00ce06841c083b71f761f7c3ee889d11361e643e087ad00fe0e7c7bd804d1a46340479c812909aa136c0068d47014617c47df8e6302813b16071802a9d7b1dec2c2480983c234fa2c6c8af10120c2a1fdc4f30a4102063e388810f65002669f8009010207c403c806f00f6334402a80751a3634cc69a8d2d056e0fec2f585e71a8e350c34e858d1a7a1f1469c8035010a1ebc3da889d10be20843f28f691a8a35242e386bf1d891f162f98ebc8b1b17cc1f884ef0c3216547c9870687f7040476843a59d6234e2040cd3f001207c404041998d7e1c1a0accd431f261c2a040c1f31a6a34ec02a8cd1010234f40f08d3302b234b47748d3c82b313647d5408180aa020403b858d1a6502067c78d3500aa34b47de8d331a5a3e3c1c08055001e006c0398d1b020202043db87b102b2204444988310fa63d3c0f2814b1a8e350c0b7819903360dbc2b78d490d3a3baa0acc5f5070201543d787b70f5a2274408889b104220c43e28f4f1a8e05641fd8d39074a13547e043a58f6e204441883810749056669181290bea01547da86bf03a61c3426a81589f570e047d54fc19a463efc6a285bf09920e527dfc5c70d7e1b9c370870d04f20d141534fbd810a3b3c7dd4fab8bda3eac7ddc2b71f353ee602180909e4f019c7938f9a9f3f019c7cf4fb780ce178c793cf270fcd3ed66918d351a8a0ab41488aae8013002466881f31a7d3ec61c3839e9f573dfc1d44fa39f4e35027d0c33d02f5002e410889d00ce002a2ddc89b0f89002669f85bb00113d9615b81ce853f0e1c0268f6485330a7c14c83209f3f17a47bf85e29f33104c23745e38342178a7cbc4d50e153b9e094815a8b7716ec02d8f968e1f) (ReplayFast.packedGroup 6 0x208644988448fa7224c3e947b9913a1ee2006c89b00191af644886bc8c4321f4310458f90e2163a406c86f0b1d14d642e85349017216429a480990b614d2185c80d06151e56405830a801b1e54006479d8f3a00323f3c7470b9a3daa3eec5a30ca1079603081e48fb7019c7cd41d9834a07622dec1a31e4906be2de81ae8f8f0e3476547b580ce3b6a3cbc7331ced1dc61c38e748edf1cd473d476b870e39ba3acc0790fb51b2e39b86ca840f069c10347578e6a1daa3aac7350edd1d4e39a87708383068c0e0439b870e0e6a1d0c387074118b639c862c8ea31ccc3aa46678e661d4a32cc7330ea10ed61c483b4850306a414044c1871a13021cfc7330eb10e7619b8dee87330e1c1ce429f8bfa199a10dc1a70435035e39a80d683c701ec71f415b8ac23842004c441073900160028d3b02b6019c1cc8d32800b078c0028009010234f2002c00507e634f4004c1e300121c8c38b871d1a6a351c6a284f91cd1078e0f18d35000a34b4004839f00ca0a7c69d46318a7211ba1cfc15b000a078c69a8009053f0a7c3188d3c853f3b9c0f1c00503c60e7c0048d35053e34b46998d350012018c0ad80050c633ce4170c3f3071213bc170460b8a7211b20e7c3631bf9056e004815b1a7a1c8c1cf8d3482b7056c69d8005001230b40e783b7077a34e41c38f5d1cea351429085250ab61c4c6a384eb1105073e0ad80051a760e6469981cf1f050e9640887e6839f0e9400485df07021c7c38c8d451a8e352435f8fa31a82073c69681850fce2044418887b0752183c26a868505a2350a0e7c3a5000a00242ef806b025613cc0e782d11136350c4398a4c839f06841c087dd104e073c1d482b309aa05aa303c09501b914760958757005603042b1841708a10e9600280090b5e16d41d2451b882611420adc39f02b50b462fb82d0873f07bc00243939d86183a16ac5df0f2d056e0ad8392853f1c8c69e415b9a6a002469d800502b60ef469c8f5d1f1d056e69a80091a76177c0ad8d2d053e34e42da83991a66068438c8d470f2e183c7b381cf0566002438f8d450d7e352427982d51dea16446a186851f4a35021ccc1df00090a7e0028f5d07fa3ed20adcd3b000a348c69a815b03be34ca0bbcf710c1d056e00485df000a3e440c2871f1a8e1f9c6a288111eba21ec69c85b5007a3df46a08fa31a910566209846a80db158c32c400599a2002400283b707ae0f2c1ef8d391a7634f41c3806d00aa016c02c8d331a5a180479f406d99a2002400283d71a720e1c1ef8d3d079634ec1db8c2d00da014473a839f0b2a16442e98d4502b213bc78741599bee1472036ccd1001200141ef8d3d079634ec1db806d010313c4290406d99a2348c0188081001200141ef8d3d079634ec696812900da13542778d4702ee056c3e388810fc63cec76f406d99a2001400483d71a720e1c1ef8d3d079634ec1db860b0c0e01b46a387131a8a174c7c3851b073e0ed4009859d09820e62036c387001217f41da807500f6346c69981590fba226c3d6807f00da03f42e7829f1a0105660d081cf039a0acc11a8158810300141db8cd100120f5c69c83cb1a760f7c69e80811a691366451884881030e1c004871f0e3235146a38f8709de17f41da400599a22024699805b101234cc3da863109b2001469e8cd109aa002438b871d1a8e35146a484f90d7e34b40408d231eaa3ba469c85b5006a3e146a085cd0e8e1b8a404c1dd0c61020635f8009006234fc04087af0f6e0acc44e88111dea208443d8d430bba202469c886d1a8216c4526c6850c1d21b62e98fa690130dfc2da8f608f6b18c426c84d5000a34f466880091a760e042ef805d0752209c44d87ad0e3a351469f8d2300121c5c6a38ee91a721ade01a808489b318c40028d3d19a2002438b871d1a8e35146a486bf0d6e34cc2f0805b09b234b41678e531dea17f46a18d3b1cc60e0468d80711cbe348c5268d3e89b3002438b8d470e3a351435b8d3300b6136469f80851a4600d47748d3889b3002435b8d330bc21edc3da881110be20c43f28f3b0566394c2fe8d3b0702136235bc5ff059a394a318c00507273b9c69e42c39d0a150c09984c082ef0b0c76f4005801233440bb84d5000a13bc6a384f11a5a1c6469a81dd1a663d5c16187dd0fc6226c44087ad0f8e3d620bbccd102ee0e4c02d8ede8c37068411a81cc87270e4c35b8d2d02ee3344004861b1a8e1c4c6a48d451aa204ac151851f029e0534372857b0092389a30dceab0727001435b8d2d00f2334400487af0f6e1ed4744889d1022217c699886d104221ec3f281a10bc2073c1598e5f02d6348c00980311e0a351c1c480090de21c4c6a48d45072634e41f28dec872700241bf85b50726163c307841d0c361a0c3188d410b9a2022782c0791cbe348c00485fd0cce394c1f28d451a7216cc416c4c9072b0dfc1ca46b79e0a351c66881770d6e00243898d45010a20b4018859d0b223eba782c6b71d5700142fe882c8d6f00141c480090f5e1edc3da889d1022217c436887b0fca3a2469981a10bc23d5c0e68f3b1a8e0acc2fe8e530e161c346a286b70b66183c7c98d43046a197468d8f6f00ea0dfc7a783b49d1307740bbc0091a6a3ce4668817700b6016402b8d331a5a346c1218faa82ef00142fe8177105b00141c48cd10012021c04280fb006a00c47a98d391a46))) (q (q (ReplayFast.packedGroup 6 0x3a74714860e9bef01a40888090807b00f414681b09bd7018c15b825a8a6b212c29a48258186113a40fc03f0b86131c146879f904a1e7c0d844c7898e0e52201c4411b610fe66d88d950b9200220f6c041012104f622f8db0812717bc6fb400b80160fe2030c6a11b9900ee1bd8dcc8017002c7548db8801707b40058d1f00be06840308d2b00760ff41f98401080636546d28db11b860dfc01e85b50f6a20a471c8e551d1a00e41ca841d1a26010408e881f01a2024c3cd813d03d22d7e0d88d4a903f0824110851d90b2352a01dcec300c234ac01d811d1a2605c40f681e91a9629b4146817b06862aba01dc1ef1ad607b40308d2b03e607a46e18d4b0bc23a0c2db803b0fb2395441188751db6183c6ca8e9d1b9a289c29284810afe36c20f6c00b1a3e017c0308d2b0a3a36c440f81ef1ad607b46ca803d03d2352c2e1828d03621f546f481f31b8617840c283bd039a34c46d282350eb217e46e241ed903e07bc6b58edb03d9207e28e8db10016347c02f80611a5636e40f98dc3078e17846d281ef03d235ac6a58e830faa37a40e6823508ba371228ec51d1b720f640f6451d83e607bc6e18d6b079e3b6c6ca40618016347c0218ea91b7201846d2838900de0fcc7dc8123023a07cc0ef81ef03d236c46898dc31aaa35ac6a5805f0b6e00dc40f83cf1b2a3d6c6e48eb107360a3c2cc851d036237ac698481f80c236940378ea91b720fcc0ef8d5503e6370c7dc81231b6209b412c800b1a3e2d7c6e28d3d09e23b14698406180c20fe23ebc70f1b2901862f6800b1a3e207c0918db1023a344c03081f303de07a46e18d6b1a960f0c2db80370fad207e02181df1aaa3b7c7dc81ef00d607cc0f48d6b05be34c46e18d4b10b616dc3ef8e55103e0f0c1de8db11b2a3d6c6e4839b051e11040d880371a253b7e7548db907fa36542018dc30016347c03085df076e0e9c4148831074a39542da81ef03d235ac3ed8d4b05ce00fc0d84ecb83c2370a764ce5503613aa60f981ef1d52370a762c15503be07bc0478d5505be35ac40fc2b71581028e0aa8188801707cc6e1881f1b2a002c1e783bd1d8901160518d308017207c6ca81e91a9607cc6e181ef1ad6077c6aa800b008a010c6d88d2b1d061f5471f8ec89bd737ac0c2481f83de35ac0f98dc31db6207a762cec91b6107b60f98dc28017045c034809103e6077c6e18d5503da344c40f840107e636c40058da487df1c8c6dc41ed822e07b46d883ef03be07bc0f48d551a9617847658d95079e3b12765cd6b1d960f646dc8edb9eba1c7c6e44ecb8b6e17846b580690c1e21d44398e551c7e3a0c6d28d2b07d23ee2755c56302fd07b62308dc50bba010475581e903da352c7658d951da711041cd4ecb9d8a0ef4764c45f1b493b1601f85b70c1e21d471c8e551d3a3a4c20e82091e8d3aae200881e87f3077c6aa41ed83be355475583b707f207b46ca4eab82460104713c06901210fbe088804100d202441f78d9507fa207e7558db887df1a1c6e281df1aaa11a46d283c303db044404b80410b6a3b146d883ef080236946dc8e3f0e461f5440f8d6b03da352c01f8e931d3a08247134ec58b6a1a1c6e281ef03d235ac6a58469007e36947938e3f05ce1f540d84045808a010c0208d4b1a56344c01c88250f3e3a0c761c1ef1ad53aae0f78ea98e4635aa400c3b707ca0fac6ca8db10d0e3502144c7af0f5a39546f481b11d26073412d832d051207e41ab879510020b1a22ac05b1a7d113e227853908a93a9e0958ec49cf7057401541578252055a10fc321043e189e3138e7a9d1309e41534e7f8c5639ee04c82069cef390c5514e7588463a32737c367064139b622383a09cd30b240b54e6380c60612725c3a70d0e05da005c00b007138fe74c87b49c4f10740684e258b621a243074d398ab6112a01cc0391a71385e35f82d09c23096c7bf83a89c0316447584dff867a05fa6fec2b71e4d04de13d81369bef1a6430c41998be206626f7c56302f937b62e7851a9aa317247d84d4986ca063a6a3cc2b0a8510962128e9c9a8b17840e64d439042123a6a0c5b50c1d34f62fc83b496bf1a1c11a8b5e81c303840e64d3b9efe1f6a69cc4251d1934d60958a4c9a6714f42364d2d816600aa691c55f02f9346e11a80df1e860732680c6310b0133461b6818c985b29dc0ca8ada949b05ac1b2818c915f18041da48a38be60ed244ec60b0b01226e0958f1a913317ac76442c39c0e0b0a449c3871d4d22462ff8ef0911b0164769488b80e23d12440c05b1e7921f60d18f1890f71cbc73f48718e5e222a437c5e51cc521b619a8f2a90d306947254867866a3802004c3870011217e1c38f6290bb019c7c8485b80ce3eea123c6a1048d21660cf8e6c8a571cbc2954433886639f2424c5c91d5121162b18e168e8b1cbc3a241b3833e06ca0d6c19f035906c60cf81b082eb05b40ba41c9834207221d4c381075107360d081cc839706840e547618e621d823b1c7310ec51d7e398875e90831cbc6ff481d8e5e38923a0c72f0e811d0e39787428ecb1cc43b247cf903a1f3a41fc86910cd204643488408f6f20443db479d90be1e72417c85f105d20ee446883e906f223441b47bf911a1efa41ac89910691ff644c87fc9013228c404479591461e52413c8a310751af645786bc8c4322bc310480b915e202a3ffc8af0ffd) (ReplayFast.packedGroup 6 0x79c6b547c381b637140228dc30bba183c6a085af1b2a0fd40a047b7827a352c0058cfb00b2036c06f8d131b8a13a468f82330f67076c6aa44e98f5a3a6406d8dc5008a370c2ee845f074f0e9c6d2413d801633ec02c80db01be344c6e280451b8617742db84571b6204f46d28ee101b6002c67d80df1a260164246c02f0109115e01785dd02121a1c3f08082827b002c67d80df1a26041c0058cfb00b2036c06f8d13005e020c3d687bb08be181c68f40db808a370c06d8d3108ae352c2db813c88af002c67d83b7008a370c1eb8d95087b175c0a0c0531f61036e06f8d13008a370c0058cfb07ba36c41e58da507be36e47618dc50eb2180422f8d551a3e016c11a809501b6397209ec0df1a26002c67d8ec3005e016403f800b19f601146e183d71b2a0f7c6dc83cb1b4a0f746d883b701be344c0178cb70f5e1eb472a8de9036204f40a0843d08ae045221ec43d0ed21dc42e98d2b052a372209ec0451b86371403d8075027905060058cfb008a370c1e58da507ba36c41db8dc5115e117c09ecd551cba347a08ac4e90a85037e0228dc3001633ec06f83b707ba0f5c6d88d95009a3b4a06fc00b19f6037c02d8d5503ba35ac0058cfb01be015c68f809700b635540d280591a6201540228dc3022a352c2db87b71b4a0e246e285dd0486078c73d845f009a01246d88d951a561a1c6a08e570079037e0228dc3022a352c2db80df0f6e36946e285dd001633ec04287af0f5a3d2471c8e551bd221e442c81b10c1e082434186871b62373409081271aaa07746b5828d07f21c8c6958dc91b72012441888010afe365425b841d1d39049e6e280451b8617746a2825b04560b9c137837b1ad5045606f800b19f6045468f8057010a04547368d1e822b044c02587b71b4a0e240d18075012e00ac09381151a56037c0058cfb196e117c23282211e1a3c840b78563089610d42de8133050634c402c808502821f0c3d941158096068c06f87b71b4a0e246e280451b8617740058cfb1dea347c04b8075005604ac6988059027a020c7a48879091a04546d886871a82183c6ca85b31c963722246c00b19f6012c3db8da50712068c77a8d1f00ea025c015812b1a62016406f813d01061ec4410812f0f6e36940228dc31b8a32dc22f84351b6205e4343848d083a3bb209eced102793bd60058cfb00ae037c7368ec58202020a736c00b19f6015c0228dc31b8a1eb46f481db1aaa397611a8d4481bf1edc6d280451b8637140058cfb196e00040168003006600d40188d4b1b2a34ac2eb8ec51b623b4472e8d1f03b6355411a80df1e86351272ec5d7012e01d472e812f1cda10d2778c87d01993b46005810d19f53b161f180089c97175c15283a1018607023dbcdc5008a370c2ee800b19f601743db80fb074e3b94415802d006600d44108d4b1b2a3b442eb8db10d0e392a3dbc00b19f601746e280451b8617743db802d009a012c0248d951a9634ac2da8177001633ec02e8f4b008a370c6e686830b6a1f943ec803d10b235ac104837b04de07741158d451aa91ede6e2800b19f601740228dc30bba1edc1d3483187ea3d6a3dbcec51b62002c67d805d10621edc0428ed1801633ec01980351a963b3e6ca85d708820e82762c00b19f601746e280451b8617743438d51021a0e9c2d785b5105636544108e4b891a10741d04d518bba392a68dc5c907ee0022451c0511eb50026026800891270f9c7d847d7801633ec1ed83d10fae36e221ac4650a850fe61478ef48587171c30c420d801601fc67d40459b8a002c67d8d5107f2344c0f581f103c2352c6b58d550bce08340228d1f012a03f468d4045876e002c67d82c31b4a01d4451845f09aa36c41e883db1b2a36e43878669008a34aa161c3b7001633ec0178d51196e0f141e483bf1b6236e46ca870f1a560a34761807f0f5e1eb472a8de9036237ac2e08d311b921dac21e84351ee60b0a106cdc503c235540058cfb07f2344c0178d51041a36c41198d1f08be369408388929d83170c74e48939b8a179c0058ec119f508ce2f3802f01fa3b12106cdc503c235542f381f11ad607ac6a5800b19f60fe4689802f1aa232cc65b8cb502123bc47678ee901063b4468f8da50f5e1eb469880751c7239546f488a3084a073412d84f708ca36541178233056a150c2e48545112634ac14681ad036208342e0880f11561d143b5856115d53bd62e081b09de30edc0058cfb07f2344c0178d511b8a042404187af1c7210947788d94884b170c2124ef187ce36942f2c5e51dd300bc0848ee49dcf09e416e4ea99d5236926a8c00b19f6016c247c1e11aa90fe66e281e11aaa179c0058cfb00b607ac6a58033091e35440e682351a3e117c6d283f91e9935460058cfb00661f947a4808500fe0fe46a88da487f3002c67d83f9077e01346ca4d51801633ec22f81011a3d123e0058cfb1b62123c1db83d11b2a01346a8448f9b8a07846aa85e7001633ec02d81eb1a9600cc0f88d6b1b623b3c68f81131dce02143d787ad0f6239546f487d31042096c6f58d311c7e36943348db9021a15d40ce848f06de0b943418e619cc206b2773c00b19f608ac4404edf9e923b6e08680829d9f179c02d81031d8b08d40418ecf03993b0e005810719f53aa622f8d1e9d1b19a46dc482d905a37221fcc00b19f60edc1e283bf07f105de0bb83a69c53)) (q (ReplayFast.packedGroup 6 0x1ebc72a83dd1d061ed46a58da50bae014c3a4400d801633ec68f81011a56107c09d80af001633ec09e8d6b01b6355401881a11a3e015c03f87ad02e6344c04a81851a9606b46ca837f001a04a4698820d03d6370a106c00b19f600c42f083d703cb0fbc0e4cee51b4906b62eb805303d6370c39187e11b7106163d78e55001633ec0188045051a3a0c0d88dc30b8617bc7988d9482e71ebc72a800b19f600c40b98d4b051a3a0c0d88dc30b86346c6ca417380963b3c0a0c7af1caa38e40058cfb006205042d785cb10020f5c6e1414180961ebc0228cb703820ce412b81eb1cfe370c0a08dcd06ee0c820a0ce551c72002c67d803107ae16d440083950382132414d8dc88277097c057cd2b001633ec09e8d6b01b635540188d1f00ae05cc2c480af1b62040c03f87af0f5a39546f481cd045601841378209027606146a5406180c2011209dc00b19f634ac0188d1f00ae040c03f87ad0f7608843038d12815f05cc2c585891a56002c67d813d1ad6036c6aa80310342347c02b841f0282021444087af0f5a08ac3dc8e551bd209bc12d8209030a352c11081b51a26025407e80af0f3604ec1748a48830b0a340d641419a56107c0b9800b19f604f46b580311a3e05046e1820d0f5e1eb40f58e551bd2352c0f2828d045639820a0c3b70b5e16d42db8d950282352a0b9cd2b001633ec0188d1f00ae1f0406d8d55091a370c2f081c91b6234ac20f800b19f604f46b580311a3e015c022865b196632d43d787ad1e921ee472a8de910f23a0c6a2818504b6352c115822d046234c415a826f04120884689809501fa02bc0b9830b0f4a0fbc6d283cb0d1a183a1f7c0450bf21d641f7448d839236c4695841f001633ec0188d1f041a1ebc3d68e551bd2123411581e4841b002c67d8057020208320f2c0db1aaa002c67d8d1f00ae01140e685ed03c9107e3518044839334ac0058cfb01b635540188d1f00ae0114081807f1e9221e40e486830d3a370c2f083dd0c1d072620f8dc3001633ec695803101b6355409e8d6b1a3e015c081807f0f5a37a43d78e55091a08ac0e681c9056e34c428e85ed07b63a346d2451d827a35ac06d8d55001633ec69580311a3e015c081807f0f5a37a43d78e55083e370c246822b03920adc6988e991c721ed46d286691b72131c6ca83e714b207ac1728b5e891b09bc0f582091d26352a20fc00b19f634ac01880db1aaa04f46b58d1f00ae040c03f87ad1bd21ebc72a85e11d06351412d8d4b045609bc17382e9036a292209ec00b19f634ac01881f11b86036c6aa813d1b720f7c22a87af1caa347c02b87ad1bd2178412d82b30076079c6a585b7057b39440d8429384de079c104851c8513395c68f413d801633ec68f81010a0a07c46e180db1aaa17840058cfb05c600c40d08d1f00ae011432d8cb5027a020c3d787ad1c7239546f48d4504b608b4118848d1b4a3aa46d88289057a107c6ca83e50526130e2db883085270b8c14984c3052a20c2261c00b19f600c40d8843d1a950a4e282800b19f600c46598cb51b921c9c2e988951f6216340298d4b052606c220fc37f0b6a0e5474e84c90986107c39388950c421af443542899a3e07c46e1800b19f600c402b80db1aaa04f404182e30bc212346d28045196632d4698807909e234f41f28d950b6a0a244184ea988ba0112736c7b51b49395e005810119f5392e2638d949b8b171c1db86188d871b0c140482d8b8636541d3c619001633ec02b83e7076e0e9a400c801007a352a400c5af0bae17544168d94827b002c67d83cb027a36923d9c04d07351d261f784e987ca3ec2246c0311dc9118e005808719f504f6022800b027a33ea22bc5d700a60e820f1c2070641036e76580451a3e002c67d80db03c608ce1ee83cb1b62079622e8da483c7002c67d805703b6352c0198ec481b7036c0ed8d4a827b0f74093c45d1b61036e0228061008a09140058cfb1a3e015c2fd85b700661ebc72a81b1050607746b583f91b923a0c69580db1b4a078c65b846301be1a041b3875507de1b943a48543022a3a1409784c081b71eb474c800b01b633ea06fc5a30b261b9a06dc3cb1f29011606f81271aaa011468f813d03ba35aa022c1e5008a370c6e280db0f66352c2db85dd01be183c3438db109d212320f2cdc5008a370c06d87b31a96037c2db85dd0c1e1a1c6d8800b19f6015c02e8ea881bf036c06f8d13001633ec43c8f490f6d049e0058cfb1b8a016c06d80df1a2608cc68f80451b861ecc6a585b708ae36c408d802f0bba183c3418dcd091a1ebc3d68e551bd221640d88209024d04f60228dc30f66352c2db813d1a62036c06f8d131b8a002c67d80570f86115c3d68db11d3207946d287230c021d646dc47c3805e015c7de47b38f6637140228dc30f861a1c6d88e4b01b6037c689800b19f6016c11984e91a3d1f861fa8fb08f871f846dc8e4b1e9221e406d80df1a2637140228dc30bba002c67d8d410c1e1f0c6ca85af1b62014c77488011b491f8602287e11b85392e06d80df1a26002c67d87b7820e021a246c0db001633ec06f848d1a2504f606d800b19f6037c689802f00b2021409e8d4b001633ec02c80db01be344c6e280451b8617743d78f491c7221e43db8db11dd2115c01c8da50b5e36540298e4b1ad61c8c6dc880190023ec2725c13d1063079c6a547e18e46) (ReplayFast.packedGroup 6 0x197c18541298b2a04a220fc48110f50a6e2af829a8807192c71d43f791520fbe41f857687c706b436988b11bb23a7a1d3c55110390c2e70d87648543209c217429b8f0e3cca0b9c36902e50a4e4588dd910390a262a886d30e8108ce369839c84631c9c116c7a3116508361c885091b2107962af8dfe83931bec3b141ad86b21bd43b1419d84e616320c2c13f02e905ce074818c82af215c45b4143902222a20a0c7a30e5504f63698db6827702fc0c041298b46193a06ecd051a1e1c8468840658abe38ba030c55f03010116022806100ce01946664061808a334c0318cce808b016402d805d1a5d00ee02d83c90bda021475f83a8801701c46f0400381ba01840058cfb000600b401980351a9636542e58fb0800704a4022800308d236940058cfb08c236c41e2803b1db504a6022800308d236940058cfb08c236c41e2813b00c1037603083b701ba0f9c6d2812902771eb474c87b5091d04a603080dd07ee36c41db803b001633ec76d8061001633ec01981eb1a95049e2f681cc81bb0edc0058cfb1b2a00d4030800303c2355401d8045001633ec2348f4d1b4900ee0228003001600ec67d4061800601140058cfb00c200ee02e803a80c3000c02280610075036e096828080c3002c67d80db005a00d46ca80311a5600bc68980611a96175c09382a101ba115a093c0611a96175c6e18d6b0e3e37241528221038103760e080cb0299036e0058cfb1b860f2c2ef8ee10016021467d4061801633ec6e180db1b4a0f2c2ef803300060114230806081b7000c2348044816308f43fc830a80c336c40868ee4807711a46d24039806a1e647b4400d89aa0acc708400380c200e40058cfb1a3e015c0018d95006a0a2404187ad1bd2036c6aa80b104b60acc06e8dc30b6a003401d82f6801b018401c800b19f6347c02b80031b2a00d414480830f5e3954006828305422d7a06ec1f100c102c603080db1aaa17840f88dc280c306340c48039001633ec0018d95006a0a2406d8d5500c23ea46d24061801633ec6b583650162003409580391a3e015c0018d95006a0a2404187b10fa601e40b584f11b720184174819c816300340958039001633ec68f80570006365401a828901061eb46f480db1aaa1f6c5608da500f20eac0b540af8b461b9a030c00b19f6000c6ca80350072347c02b828901061eb474c80db1aaa15d46d8804508ba39b201cc045001633ec0018d95077e36941e881268007003406d8d55001633ec68f8057196632d401c8d1300c236e43878dc30006352c01980af1cae020c1db83dd08061dc2057c5b70066178402b87af0f5a39546f488590362351412d8273065a08b411880958b1a1fa410a400381b63554006805100c236e43878dc30bc200e4689800b19f6347c02b85d708ae13a47d884411b4a0edc6d887b5020620ac7728f4100060372030c0391a26003468f800b19f601846e18d1b1b62040c3eb8463012a01846e140958f5a3a6401c8d13001a014406d8d550b92346c6d887d70f6a224c6d240618072344c00680510e461c746b58dc90ba639c41d0844708763a1201cc0391b86003402880611eb637242d9800b19f6347c07e8095005e015c0228fb10736175c20e8d4b015e1ebc1198082815f002c67d802f0f72395405881b102de0a0c0a6406181b635540058cfb1a3e0edc3e187ad1d3201846dc83e51cd9018606d8d55001633ec01c8dc30bc2347c1db80fd005e1c8c6b5806107c60722030c0db1aaa002c67d8d1f00ae00e46e185e10f861eb46f481cd04563d2443c87af1caa00bc05084c30c1e1a0c6e6837b024a0a4a01ccd1f001633ec07e802f001a036c6aa870f1b7200e46d285ed07923b9201cc00d0b920144449400d81b635540058cfb1a3e015c0228d2b006204f46b5800d01f601fc3d781571c7234c401c85890bda17846d28dc30cd236e40308d950d3a1f12030c03107aa131a01ccd1f001633ec02b80db1aaa34ac018813d1ad6003407d807f02ae34c43d68e990f5e396401c8dc300c236540578db107a21ed46d28669025102be022869d0bde002c67d80310242344c0b880af1b92171c6e2861907fe04a60f58db9103e352a057c4c90522050a030cd2b001633ec0188d1f001a015c07d807f0072370c022869d0b9201142f787ad1d320e9a01cc0db1aaa04f46b5800b19f6347c02b8d2b0062003407d807f0f5a3a643d78e551d06352c01c8d9500a6175c0d68db107ba1ed43a48da48073036c6aa800b19f604f46b58d2b0062347c02b800d01f601fc0ab8d3107ae00e40f28db0807304f46b5800b19f634ac01880db1aaa347c02b800d01f601fc7a4887907ae16d43d78e390f5a37a412d82e91d3a35043d887d308fa0672006cd2b001633ec09e8d6b01b600c468f8057015e04ec0068db1020601fc3d78e3902e601846e181f50252365401c81411a2501860058cfb0062015c081807f00c21eb474c87af1caa01142f781eb1a960a340d885af105905ce68f800b19f6015c06d8d551a5600c409e8d6b001a36c4081807f02ae34c43d78e390b1217b42f08da51b8619a46dc83db02e6392a0abc7ad0b760adc0ab41738252370c0058cfb1a5600c406d8d551a3e015c0068db1020601fc3d68e990f6a36941f38a268253002c67d8d2b0062036c6aa813d1ad6347c02b800d1b62040c03f87ad1d32)))) (q (q (q (ReplayFast.packedGroup 6 0x9ec7f1ceb303192e9e37a8ba681e703cc3b04fe18756101a7efc321088a3f763158f929fb7381c0a94fd983720a9a7ebc1fd0cba08f27eac6730ea53f4e32487969fa30eac2384fcf8a6e14f42294fcd83523ea27bacf75047113d631b81f904210c1e36684c2858b165c37040f59d96104c07a84f481e70c1c11782c481e303cc0784fcb89e6147a10bc147042d023604681f49f931b841544fc78dc20aaa7e2c145028e00aa7e1c6e105593f061748ac89f7f17543704fbd81423aa27ddc07303193ed618d831105513c0e1c58f028d97062c705816a84fb09f43654faf883218b27d4c27b00553e3e3818f8e882f05140154415882a105c1034fa782fe060402480d09f4b06040bf80491e193e8e13e83209f3b16542c8870c9e2f0e2c78b46b58ce61ad27cdc02102d53e4e04e82069f230db43b94f8f8dfe16b27c5c2cf03153e16248851a9f0703640c64f7f86ca0c826edc6350902376c697c6351a5d3d9633686710b593d461a1817e8d6b126c35a443b86b610ea778c0531de13cae1de8f5087270f0c1c94f1b8d523caa782c5e11e3535461e48f049127151c44943e38ad60f8a036c3c31aa10046008806c90fb014443e47698ba61da23dcc35b0f7137b62098dec9c0715a47014ef5832e3bd2263c349098d130e1a084c288ab0f7c22a4e5d80b63972212c037084939a60988e6883930d640e44ec18ab63d926fdc03f1d81049e03381269ad70cfc6b5466387aa198a435c33510d504ee1a3813a8d870cac6fd429d853a1b0a7a7c5d31e9d351619f8d449d7f159475f48af80f622ba2dec0530b793df60c08efb01a107262b681c89d9f104c249846e8ed31da42b18ece9ef30da407c818e89eb11ac2a185fd09ea0ed26f6cded08993dde3be876e97d72fac2a14d4982ce35227bacdd70eca1d8429982bf0b193dc6075818c9c07141c7014f6f86aa10ea7b6c36d0ea93dae33980d69ecf0cac1444f658826124c2284f0780e63c1a7b1c0510f693d862b181809eab19343cb4f53892a146a222c36d031d10e621c84450a853d4601a85b50bbe02143d787ad1c723a641ca850b087d07660ec818a8d8704b43614f4f80a20e827a5c06b1cbd3d16277870a9e8715fc3c4439380ce35420e6c39303993d0624886e890df019c4374f3f807e170c7494edd803e3b7279ec03d1e773d2c3ec4f398c9e0324328403d8b8600f279bca21027e286a798c5cf009a11241d04f2b8e8e3c961bd878a911b17ac4464f1b8b62183a78cc559066e1d0a40cc7ef103117961e285e49e2f0e242354f0f851a2aba152c04f054928e60568a38887f01741d443998b9e0fd421f83989e0b01740424e9d9d8e01fa213c42707ae3a72781c38908e518fe31f86450b5918a639c86290a853bee71580491bc13bd60ca8a1a9de7057c0b2802a9ddb15ac398816d0a9a2022152c2a51ce13ba61c3838b08953b96321863d0b591b7636e86df0b593b861b2816703153b6e7158565069605fc02483a11de6190c1cf4ed386ca058c0c34ed18826112c767c5d311463ec410bc0c70305084e10b82fd04253b2e24a8f98919325140c988c89d8b361467883bf1b313b0e08a846c9d7f0d2c3a844eb89d6150a427c565109d3af640a83749bc315946f0430185d60c02754c32711013a3624b8e8a9c8b173472286509ce317540e0452b8a920fdc2954e6d8c92112a730ce850981395e33a8e56845b1d8c116848d85d6123272cc6f309c1395e1b587529ca3214c6ec82329c9703047154e118aba1ddc2c24de1869605fa221c34b088638aa6e6c6f516ed110e2218796901b15744064dc9814204e46914dc5818205f23e9c7870fa535162ae8d449b87152c40e44418daa11026dcc1f910d936c61d986e89b4b124c2c04d958aba111a6c8c6d30976200640088a49ad70d843bc837c9aab106c04f4d4b8c6a0c2e23e830a815f173405786529a8b1e1471d4d318b3a3de2697c5550e8534ae0fc80949a3f1cc437a82731df61d8a362c12f0d8a1302689c51315c534462ae8785088d343e19c837c9a0b3a8c1ce4cfb8e4e08b43b14cd38efe1612659c0a11965333e2c687e9042133362af8f32996f12a42ad8ebc996b10bc2988576996704e40bd4ba78cbe1d825afc8a70fde2202524c5470a2615da456c0c11c61224e28984ce910307e410a486b8c7615543a2484f869638ea40fc5550a551fb6209844a86030c9c40f881506ea0c0c1808215052e1ff43f6481f8fd61fec40f483186ea0c0414b482d8a161b4c393482b82aa138625d850b09c1207e10a8307052d02262e68088901b1e0479948019096133a0ebc1d71e2d1e763ce880c8c8f1b946df46418c8e19042d646078ada181a3f0c6f30faf0d543b147d3893e161a150c30b0d1a14c415088868f9f197c43d47c38ad606b23e0c4bb0a161bcc26788ad0ec518861a486208f7712ac78147b98cbe1d923dac5cf1f611e6e70687408f33074c16c475984e61d2636d85888e1f0dd46fc87428287050c214458986621622310c55d0c411af624f85808b770d1c2dd469d8f9e213a310c7810805181e37987628b77157c09d458b913e20722c4c2970ffa1476452874089d3376c39e44c986761de4263ce2b0aca089c71d44c3836a0aa2247c0bf1c55123636c872688c702fc0bd44578942161a223c4a10b09110636c8ba68877) (ReplayFast.packedGroup 6 0x1bfc16782d30642086404e817b08c225640df84c3058a41624acccbf029e010c4ac4131868e04c4095821902f50b2e4d9823f01f60b2a663c2cf05ed162e169858a997f420c55b49b3847e092c19e902105ea3db419e902106da062c1678cd101ae1cd42c5832104be3f72125c24b1cf125664ac810b021a332a4accd03020e3352450c959032226ca125c25f049639e2165ce4104dd092e11f836105960cfc39a8f6d01ae35ac668818b04963f741908b810b1704c4450424b8496162a450c6c705010b2e73c8b0f151a2c3411f836117022adc1658e4115450b2e06b865b03f218dc19a88a084971cd416582cf0642092c222458b8e6a0b2c1678fde847f2c4465f858b047e03ec73c8b0d109e38ac31780a11c862a8c1378f5515e6120415085271edd06161978184997f162c56c480f9c8609ba0c2c5530309162e12f8e43047e2a34586858b0e622a8c17982f50cbe0d6c0fc8ac9156e1bd45d38273065a22e44078cbf1ffe331a2c5c33f204114ce299858a9a1f05ec36d81390b112dae40d81c8847f2c3c5868ff1047e39e483c8dd315e6390c31a855509022a8c5b5865f1a1d3fc6586823f1cf241e46e98af306ca390c551907b1fe141e6721823f01f609ba830c32b05ca0e9c6fccdf91d49343e150841f0d1a03fc17e8de2847f097c11f4be18ff222d45d34b878ec21c64345423f86be08fc55b8b8185ea343a11fcb0d0e6208fc19e902104ae07bc1798b6b17022d1c5b48b87210a0cb40fc865f04e622d445c880f0ff22f84080823c97032a8c198835f1fe22e04546865f0e6218dc0fc879d0fd22214440810b0d192e065a08b8103f21b5471880a120c108fe11f8ac9161a2a3458783310e62095c551865f03f21e7453a889f108108fe5878b0d151a18dc1af82f304ae2a8c1ad81f9047e42643fb9078847f08fc7118d6ca0ef0d7c0c5420b865a082c147828520ed2d5631b909c852f0c9414b4227844e09ba5a5cb4b05ca2d527f4c32b083d03ce6eb87311fd203ca843c32b0e8514ce1988dd7210e14cc0d64ead8bfa3ab284fc1f9065a1e5284ec6d50e7d426e15281f4898f131c1374e1b9c362e9a313c84f1d7e0d2c399835f204238ac6f082f3053a095c12f862685171fac3ca828b0421426631b83351bb24264844c52d0e85388e7118623211142660fc83350e5e1fac3ca828509e9425e70a8563108a104c7058fe29eab0d247aa509586920c82849c5d30dcd42462308cd0a11f19cc7c8508d8dee142c393419d86ae0672364c6c9097e0a0213fc27f05b5422e0108013019d421e1399086a113164434050878e621bd40795085977a2da45c38ba71775420e1758ad89fdb22c430346d786ce3fb2367c6cf0dae163a840c5f30b5940f62b08649082640f283fc7751ed541f66eb87b8a0f70d4c1ad8ba2a0f3197c7c1823c96d72e245aa835916d50926124826e9fbb092c7ee4ef986b21bec77c81c8a0ef203c455873e847f197c6b8423b847e0c0c11d50759c1e41ce70c86068e93156409f8748a0e3171c3714ffda0d23ff406842318dea08c2837c5b7036141b61938214a0d70aac02782a8a0d3006400780d09aeb1c2c6ba5067804a005c06650438dc2410a832cafd0a2a2b9a806cfc115b11ef607c8f79082619fc3de846f201a124414f50638b46166c38641d78c6e1d120b1c16303ad418619a863710ce417e794873ea0bb1744328505b8b36194282cc1631cf53e8e39b8fa2a0af14e420d8fa6a0ab15843248f52a05740ac75f4fdb8aca213c7ed862301ad085e2b18343042d03d67c8873501e9414e209867308dd387e35f8e1f0dc141460ab84dca09f12fc2a14fd98686051c7ec504d8f3a204a7f1ce071fc5105e1a18563108a004420b504b8b261b8220bc4171ea1412670c90028d3f150c27b8d330d3e11ca823c89f0511411615385d50555410e1a18147055a012c0bd467180f205aa336c413092a11bc33686708e8b0cd410a8f290e891e661b287989eff09e47bf50418272378281fc2a9064206ac0fb82109eeb0cd41444415882a0c82313c62706411ffe2b08649073d1e761ad87f51ee9071e0e381c50f3903ce1ab8dd70ffe03cc2c6502d86c240b281ec51b089640ee0268f20a0731e0c1be4de78cbe0d6c6f387b8a06f108c6fd503586b6197c11e50318c1a1a425dbd031176d40ce2fe8708a06335245c34b8986ae0d6c5c4502f8bfe1c22338c49508de19c42d6863f0ba6112a816c77d1fa940ae1518de0a053225c40b42a189020d6c32f82a0a04f15946f082a3073d40962b28e2b044e0e7a7edc7331eda035c2fb8fda974f0d5c5d35023802e00a40a5502186be0df22fdc5fb0d01407e05b809ea03b1084265501b9d660622320c6411f5e16b280cc3bd19c914062348500a02f09e416c5015890210ba775ceeb0315404e1a08147018a05ea808c89f1bae0722807c53908e540362098472a0170eac23550098cb6375c3b0500782720a9a802c5f10e11400e1ad86069fe3197c31a848110f61a3417e8885031a1fd47f841bf868206fc0a382a6a00301ac0b54fff8bee34c43844ffd802605aa3ccc1630f313fee2b687b89ff305540c54ff786ce1c147f54ff58ac6146a7f9c16b04f709ec09582a69fe3036411e4fef86561d027f6c7050ee53fae33987729fd314cc3b14fe786520c9c58d4fe5862a)) (q (ReplayFast.packedGroup 6 0xea639b8735075232b4639871107aa13bc64d43a98e6e1cd41ef83d718f231c4187c4ef0e2101160f5831d06320b640f483a9219e011485f830f180f0f2c1eb8c68861f07a48788bd0808b011439b8735061e1c245ef430f98320c3c6034c198e6e1cd43848c20861f0adc187885b1cc63212187c7370e6a1f8c3f2830f1e923d6404284d5006a1c4463c4c078e6e1cd486c43a983d201140f5831d06320b6439a85db1832311c5e58c41189e0f2c60387ad1d323e5c1d44c0787961edc0428be50062088460382a5219530660f4804503d630642fb8cad17be308464683cb1cc61f947a48bf38f6e021438f8bf30062330c11082a5182130660f4804503d60c7418c82d90c06306415b8c1f18393e5674c8f94983f164439b87330e3e1b8460f4c198bb607ac0f4825b0fc61f941878f49105e437426a90f5190a30645e88f59076e0f5c21e8c68a1eb07a41d483b721e20f2c879c43d217d43c61db81e917ae0ef421e8bcea1df31f41df8be290bb30f460b8c5510ba318a876d0eb17aa320c1df8c70a1d743ac5e783c918d143ae1dd83d517a1401639b87352009431e8638c6321d31c7c66150c78e32431a873c71918ad439638c8c52a1c7319438c8cc8a18b432486250e188ba31b286fd0df07860f3c63450df98fe0ef463650c5a18a316286ec7350e15436e18c818aa1b31c2462750d78e32323286acc5500ce30f2869c3190319434638c871718b1222e1f984f11115433e39c873703460e1c2eb85aca19b175438a8caaa1971c7c62650c98e461c5c63150c78e263182862c719194542fe6428c73077e2f5a6c9c5b50b6631da67cc33f217d07362f081cc99db156c799423d85fa08f2671cce319da36041ea8da299c7338c67c83bf1b25338e1dd83c919c53b66060844e9b5300cc0414d878bda3b620d9c03f036513166d48daf098a361a861caf5151e02b453b50c1867e199a85fc7850ea142f624c8580a1773a8c7f744218a261b4c2aa872f097615a4524886110c613646ec84cb0e821cf417f84211015196632487750cb142e619f87831fa542de1728374a16b0bac40d4801874e1b6c40044e58de61392812c34920493cae02e8f2a9aa300cc6a85021867a40823e0c56d0f81347e1ac8d1e9d4f01c47534e7b80e239ea44cc067113108b61aa822ca16713c483e4b5786aa0d4c1a88b56a163167c2d08fc4a15f0aa445182a6a15b0cd43a0440f84da103a4aac9550da62592855c27910ad41f603c83b48c8318042d642038b5a080c320505799ba41f4679440f84c6103c78986a10d663b2c82b8fe8a1530d141cf505788de0d0c82b47d78ad61f5a853c41b08d94296010801301a1428e45f8197121142862b2839e881f1a84207509f871242762a0846aa1330e342d4859f0e1213ea842cfc502fd103e131840e9da33b446c683bf1b3d420e7688cdd20fb0ef46734ed187960f5c6bc440f881e06fc2b786a90d6609ac3c683451da23fa41a2907a9da3158481e8ed10ffd41ee2b28e2b012e3df280bd0170735410e1a290269ebf0a8c3ff440f8ade09ac0df878d068a1aa424d840f1e020e7c36f8617081a102428f900b0826410c1d04edb95aa141c56b4e619602141c584440f8ade3d7c13581bf075601d423283890d52185c24d840f0ade1e341a28fe91db639840138416a087410c7f44b338a9a15242a38b32a0f31e8c3945045868a1b741cf504389363c040a38f50a02f0d0c0a3804d02f53fde2b0844a9f57158c2254e618f1a3eac2b28e61073d3eae3c68f0b0aca150a0ecc5ff1f56076205ec0bd00553fc67c8836d053e062a0dfc26d037d3cf66cb8da7079633ba13fc3670dfe09fa737c50d1e791df639a82791cdd06fe0df877d1fd315bc77a8e7914493f7e2e986e080e701c403990169fb70c9c19589829737152c2a48b9a9f530d0c70a8fa9064116762ce85910dc13f260d181a91f913d860608f609f9316ac2cc8fc89f8f0d0c2d18f931f452ece2a585490a8e2eca7cdc51315a914f629e847285570aac35f88569e7b144c57d4d0385d2288a42bd0451f8d20162b484dc803300647cd41bf8ce63e443758cbf0eea1df40df8805032e288c5198a2b1ece1b4c28982e91d4520163be8775037e334407783430e6a0db484b8eeb0316390c3398f910dd6385465f8d0320262afc40282e3121200ac0da827a900b055479e82fb100a0be41634805900a215c0aa890915aa3bcc7018ad69e7b2b744848ad505123bcc36988a515ae1e8c8464d078b52167c3864d038eea1df45418a9915ba28946dc8ad2837f0db40c5815519a203bc7758e430ce63e4437583430e6a385465f8ff704f21bfc167815d0642340c6838207037e24247594d078b4a164c8218e7a9a07065c5198a2d14563d9c71a8e0299ab11e4818481b86aa206c3034a07940e2202665c3651ee132fe0758cd0941302b43a240899d7e02244274a07a0fa1fa24dbc959013a28ba4d9c7b91c3234ba4acc35f1ee10b4e139909e85970d845c042c58baa1b8a140c0351e79092e2098491089508fe17982f5050104c62c58320821707e4058409d936608fc7b680d70cb60db4125873505960d1c70a8fdb19a2062c6e98131013a4034085901315e63acc5048a071fd226da085c58b05ee086468384610216359204ec36d03161cd40988cd1068e38547ed80d71eda) (ReplayFast.packedGroup 6 0x3aec5e983cb18fd021e2a0847280a7321463983b91925012e39b87350bfa0c3a004c1db001101160438c610e3a316201dc7390e6e0e2432040358e36326a004c1e7001100be39b8735005d00c639b8735206500be2fe84ef0e0d00b61eb8c6c801307ac02980fd008a1ce439b87350346002401683890b5a1754655802f09f21c1a017c715195900b60f580530012433c62380fd03d2321485f800d195a433416a40098376014c0f58c4700b6011439a85db0b3e164416a85fd0bee3214654802d0e160acc12d87e51e9200245f6802f020e07a404183b721e500266548c8503d2012c11081c10062300443783b7078a42fc0048c928063088402583130a76068c038809702264214790402d89aa13cc64d83c9007621bc0168035005e00c46008c7317da30340388221022621f479042d580a607ac07e8cad0e6e1ccc63442c595820ba456842a59dc61f947a48f8c844734ec6c341bb80a607a40f58bd680ff13cc383400d8bda019c39b87350e0e0034384406d8e721cdc1c4908080a703f402281e900a601b45e5807f179d06de025822102ef044c786407f83d206dc5e8872317aa13c40bb87370e6a01fa0dbc5e103d20ef438c8bdf036e1c8c6a0871f17aa2fcc5ee8be309e6385c5ed41b7877a019c16a406d80a603f402287370e661c8c38c871f1f7e1cdc39987351b2632846618cc5189a13cc168805b0e0e32ec2fe8c8b00da32543598f4280a703f40298223010f1c8c38f8ca080a7175c07e87370e66014c38f86e11899014e0db8087219e175c07e87370e6606ec2fb86e10bae014c1d0843d07ea0a9438f8c94854b0f2c71f88730e3e32ec34385e51e0a2fc42248cb08377021c0db80fd037643a4111c5d70e6e1ccc37041bb87963eda0dbc5d701fa1cdc39986e103d21c7c5ee40878bae0e1c0f480fd0e72150429d81a3010e2f4475681778e322f7a043c08702ee321c1d486a9191d05de04380fd0bae0e1c39c85410a76068c756817707521aa487141778e32000a043c0fd010e06ec2eb81a3070e14ec39c85411d5a1c648648ca2810f03f40bb90cf0bb60114620805b0e3232342fb8c89036e21cc43c8de91e92096c72e82b317fa01c41118c8307be11543db808718162fa407d8221012e3bc2111c73509e61c2a0dbc6b71e0905de8678683075205dc6438685191217dc86b4177a19e175c1c387390a8214ec0d18ead0bf21c6465e8685000503f602281e9179a30f407e8c53219e05dc62a85f30bf2316c62f8223219e17e462f85f318b601e40298387034606dc43988791bd23d2472e8bf9037631641ef8455181204ac01580970f6e2f9a0ddc3e5087906de86785f318b61adc0db417782ee07ac62d417781fa314c86781e9179a30f402d83cb02ee0b540db4109805e042404141b79e0a31741d486a918c905de34183a918ba1a143448c5f18ca315c2fb8c630e661cd47a190d081fb30f407e8c5503d6316c2da81e9179a0efc2f6805b02ee07a45e68f2b18b21ccc39a8683075231743448c651e86315a07ec7390e6e068c1c480fd18b6172c84040fd987a01140f48bcd01fa318c2f5838907ae06dc2fc8c5f03763504111c6830d0a0ea462e41bb87ae00d402d887310f237a47a48e5d01062fe4086845f18ad06de39c8737034616b40dd81b681fb1cdc39a84f900ff17f4383404583d20c6418e82d903d601145e68c3d18b6016c2f0807f18c6088c1528c53058a1cdc39a8d410d060ea470e80fd18b90b1643c8f4909fd0a960f48bcd03d6316c111805b0e72150429d81a3070e175c7568c5505aa433c2fb8c5f03460e1c29d87390a82175c7568c5500a607a45e681eb18b6088c39b873305da318415281b505890bb62f085b30e3a0e4c3078c5918ae1a141cc8c5c854b16f41898733063a0a94155422387ae0f2c6298c550bfa433a03fc1e9008a2f3461e805b182e07ac62d8f570fca3d2403f8223076e0f5c21e8c5284471c4c63082a51a7e302203fc1eb008a316c61e8c171eae37a443985e103d22f34111807f18ba0f7471241b78e6e1ccc38982c518c101fe0f5804518b630f460b8f570fbe38e40f48bcd0446088462e8be700fe314c35b85b1187a305c7ab8de910e61bac2f0885d0c1e307c07ec68518bd01fe01785b1084d01160f581e90e721cdc0d180450dd630646108c4700b63b8c3ef87e51e923d64639837f006a021403f90bf07a20e2464982ed050603f435c81b70c0616b235cc5eb034239c40e08cab0b5e174435c8ca71f66187422e8ca881fb012c5f680fd08be3002176cee30fc6201c15c87330e6a0bb41b78caf0d661e2a7acc1eb0e6e1ccc2eb8c698e2a1b84655460383d6311c02d822117da00bc03f80fd02123004649845f08c2180a610c71900890ea639c87330751307e2fc90cf21c130660f581e90e322f5a5f9c7390e661a0c3428bd90753088c82e404583d60c7418c82d903d21cdc39a8045075240cc5ef43a987121ce42a087370a761cd40d183a9188e305462780590bfa3ab486787110baa30fc2778c4d09fe311460c87ae8753016c1d485fd195a308473187e51e9213fc63c8bf30d6f0edc21e44ff87ae1ada1d4c05b07121ce439b87350346433c2d685d5075243a438884ef0e6e1cd429f870909fd0ea61d487370e6a32b46398cab0e2200d404284ef0f5e326c60cce390cc5))) (q (q (ReplayFast.packedGroup 6 0x11d42d285970ca2193c4708959090508fe65388d283d732fc15740cf91a60db42cd823f099207ac2028017004a328c42e8f71100e156c2bc80cf2046176c68587131a4d08fe11f88d3080a166c2bd8925129a19fc4a48cbf119919fe0ca81971185132646981eb0b3616942cb84c90ca508fe4ac840511a608fc33f81eb0df20d846b58f6d0e9e062a37cd067076e249400b8029029616942cb86510b52166c2ad85790bb6342c3708d271b5e05c44aa467f92b207ac46987790e6a08fc3bf856721221a222b3c5671c0d176e37c8a13130e18e44f543b7918a23c211fc8d30e6a307c469885d080a149446980250b4a07ac39a8361067a08fc190867f040d08fe1db85bf03d616942cb86530bb6234c42e8361080a167c1c48029003e16a412b823f0316408465487671c9224c437c8d9b0006354c7db8d5e83d7097c0f54ca982ce147a0f5c8d303d621744a68ca7880a328e1b6818b190f3f2c7b641eb990e07aa644c23f0641176e84888d283d724ac4698405191a097c47887350b4a165c64485db0b36156c2bc864f121206440f58db2919b064c0ca88cc991b23c44628924991315742cd4c87997e234a4f2c389070e362c6ce83bd1b5907060e090be91a716942cf88d2938f376439e494d8b7e1e4a470c38b070e158c065844c880b167c2d2840511a7390c34046898b4a165c1c5838720ce113422784c98ac21942157c2af11c211fc4f2413d8a2604f2262c02511ba233419e84c50aca13247be44c58afa249428988e10b4a165c327864111ce07ac09e4483918a1a22202ccd1090611841c48387080e07cc20244838afa24940818cd1129a120c23088d3020627144e785a50b2e0e1c2df864113aa193c26289c6929b040c2be89250e6a307c469c94d032632fc46942af88fa0aba4afc32b1a5d120e23a85d70906238424289ce8907122424188d28d131a244af469b8796336a349c38b070e1a6c3498faa97e30edc5f84c6998d232fc0cb88be918732fc4614c7f8326239a636c513123131a63398f7712113086324884e983f158c7034c1985de0df25f3cf61091e2f9a605c3191ee1301e2a98bfd8db238125f9c5650696213c7e98bf297f30d24325866688070d2420146b78ac21ada5f9c64b1ef92fc6292810297cf194c42741838696060a3a7c029003e0b3c3a7499b8ac63712216cd2f0c6a229c41d842c93031b4c3cd48d78f2202723cdc32b0f351e7e1988e0d074d16fe39985651c0d0e5613c82ef06ba0b62157c48911ad047e703811f0e661b4c498411f870e31f42df800906260c7401480171302266c157814b072a0edc08f4395870e31f40048c3b007e1e7c1ca411f8712323c1c38c7d0626007c00b83b921de326408f80909303002461d8029002e0a0c14a8979829e304a1c6c38b071a33142a148c5832622fa43ec8630aed1f8e73985768d6f0e2c1c38e6c8afb21f42be86b70b0115f62be88c50fc60e242c386991e0115f62cb88c50206271c2ae89d50da616a4370855b138a157c4a6853b002e00942be84b511a6033c0548d16918b1f8c2cf85970c3221f624c8389070e101c0f987e290df11842c3485d8abe166a403c55d0e66381a3f1c6ad07120e1c24c8404898b18d426247b78ab6369237cc6f913ca18ec4c046f98c6a18dc4bc46b789321ab648681038d6e1ab41c481030df20eec1e983cd1b31040e0f981028e33157c2c146f987120e1c37c8d7b07b235da37cc3c707823612356c103070e1be435b81f30d591c4e0b888f08df31be41c483871af2040c0f98d9f079e365c3598da28df30e241c38d79076e167c2cb86b71b2e0f3c30c8d9e8d6f040c1db801f002e048c04846ad8d5a360c1de8da68d5b0f0c1dc8d8c82070e1c1c486b70df20edc2cf85970c320e1c1c486b702061be43568ce28df33b441e483df07aa35ea35bc1030df21c4c35686b70e311c4e1c3838919c51ade1c483870e260eec1e38cde8207040c35b471987120e1c82b46f98b2e167c1db86f9070e0e24841861919e51be62cb859f076e0e2438c83bb0df11c661c38389076e167c2cb8cd919ba0f1c30c8cde8e2733641e98ce88df30f4c30c8ce88d732384473863711891ade1c483870d6e337467383b919dd1ade1c483870d6e0f141e88d788d6f0e241c38d83077e365a118c23103591a262418489129a179446146418b2e16a437045ff8ab63ba22bec38b071a15f42a1410382060e241c385fe8c070f5c80c45ff8bfe33641e08cda8bff0f341dd8ce482070f5408145eb8ab2050c78c45e5893a175a2edc57b1c0d175e1c4838b01d611b22cdc7351c0d040e1c4838707b60f246bb40838b22166c329405780ae040c1ee80828b7b01642de45d58b6e183a2dec033010913fe19a86370a961d0a1cac03f072913ee2ae8cf889af17f442f447398ca1c8c65744558a7e13ec5e58bdf17a22f5415c84d716f511265ee87130e3a2f7c0178bd4884f1ccc39a86b31e490fd664a87130e3a325c0178c90875317c4006411f823e0602110c6b304410b3639b87350bfe0b3438443998df23eca187c7390e6a09142fd42ed844232e216accaf0e263312110c7330e6a3d0a0f5c8e70c6a235a0f3c57f0e661cd4356878883b7076c5e88c7f07b6320a0edc1db17a60f045ea41db878a0f2464841c1980e2f441de8bce837739e47f48a2e81fb) (ReplayFast.packedGroup 6 0x1546648c5118ca1ce42a08735074617b425387e5024e37ac1158c2300e2300c11a8cc10bee1a04351846c894f31442f68055199231940048c3b00de2f8c01987370e6a3d246a88ca5094e33141fc87d51bd2049c6f58c2300e213cc6018711046a17dc66044a78e661cd470f405598a201546328009187601bc5f180330572178c3ef8e5507f233142538079191e12cc79344a798ca002461d806f17c600cc62880550bc61f7c72a83f9198a1f947a48c230b7a12cc2538c8e89673e1c87744a7863201d40c7407f8e6e0c6439a831d05b60b642f8807e89071cdc39985c70dc10ef60048c3b0e660a0c14782e18dca3312037cc6503e632bc259806f03e632bc0ef8c51094e120c0918c65001230ec18c831d1f72304c74187d51bd2398c6118e8f0026011c63e83bd191e0b8427882db02d501be0f98caf03be31442538c65001230ec189831d0036003c037806b191e308c1de885b18fa1f7c7c38e5505523a0c4bc44a7898a120c09184a703e632ba253cc650966002461d8c650e6e0c4c3998735063a129c60982a71d061f546f48e630e3e308c66290e309e63c7c264c5910e0d129e63280431f723a3c0378c231bfa323a241cc65090607cc65790e31932129c262c1df18a1129e25384b38e463292253c009187616dc1708c8f072633042fb800c890732640f98caf07860f646478ca505c2438a228c12f1c160c340bf44018abe3bf47b9818a876f111427c847081eb19cc07a438d88a23d8c745431b86360c44153438b8caa173c22640bd8e661cd43c540b5802e02d405e4389802e02ec69643879e62424c1cf42af9db62b620f5c6f3045904f63698dca823f212c41e4017802e07ac49240cf8da615443e04017819e005c85140cf827a2494403838d0b2e04f4492811f0b521b84067411f8afa005c2bd859b0f15033e2be80cf0712047c2bc8f00827b15bc5f885e51219037629d8584803f1b4c3e0401792b2037400f801703d6249406785a50b2e374c1af892b055e244c72188fb0b7e062c32789310c8218d41c38f911232108409e84f3123d0e1e00f892b03d6033c49b87890cbe371a012c35d004904861778e66805315ac3dc401f803e07ac7708029019e0e241c5849b08d500a629186ac803f07ac4928c69019e0e24014801f07160d7c0c5846b02d6126c292909882331f8c3e141038ef21dba00bc959002e03760f58c8c804b0bbc77340178b7e07ac5f880170232126c48640178206307c09081eb023212dc00b802501a2176c2cb85a90dc224942d2865100523e840a7838720421e241bb80dd18da07cc2008d671b6a1c7c6db40dd819e009419e8773002e00a40688fa1029e07ac492836f0b4a062c7218c6d040e1df468384f3098a03740838cf4870f07ac00b802501a2176c49285a50b2e1944067837b05de07bc3b78cfd1a2a041c1c34121823222b424e81eb019e0e2425b811b02420eda202ce6906410e1e35c838687ff152c1f1c81d0a1a0fda1dbd00f1c5d0e362518118870f23ac47388dd07c6231a176c639087504660678f168207033c1c4909d0e661cd40f583870232040c49282ed08ea12444ba89d513b2273c2b586370876390c4c842ed8e661cd40f583870b4a165c32885db05d90e1e24d84950232040c39989d512ea16942cb8657138a18ec24142ed8f1232e208cc53b0b3e0e3408c83ff03ce1ac4161811e823304641db838d0a761ccc1c5838702360bb42538453080a419a253c5a50b2e1aac3284405862614ec1c4801f070e05fc7dc84c885db10141c681190e6616942cb84a70ca20bb2202c38d023212441db838d02360e2c1c381190a7618bc22990670626007c2028fb902fd10161c38119071a1ccc1c481c112ea275431b8495139d04661c684050b4a1ccc2cb8657076e1ac424185670e660e241c38119096607044e289750c7627522b3c40509360c641c48017070e062c74784c983822432241c6b3197110162d287330b2e195c2ed82ec876f033c781438d819e427a0f5c0cf07120e2c2be81eb0afe11aa0f5c0cf0afa0e241c581eb0af211aa14cc3c307ba33620f5c80703d508f670c881e83d7165c2d486e1023d033e0f58925047a157c0678f330d42033a11fc3650315047e08f838c847b033c1358909047a22fc0c888f084631b4c174823083d708f4851823d03d6033c00b8025047e0994068423f876e1694067823f06be00a400b80251f4238bc29d814f0d420994810820705310ede11e83b6847f19dc067423d8bae1a8c06741eb83d61074067868307120e2c1c384050d2608f47d58695047d101606788f10326101425688be880b23c40c985d7117d08fe6c58d9d1b5a27942da85df1a8238a443980011f2908f624a80ce83d7033c1c5838708ea1adc0f5844b1f56175c0678c69047a23ac0c9896a847b22fc2a2823f0ad611d4067865b0712064c4aa86770c16250406c835b0eca22c445a8dd90ff208f43a0423f98fe25920f5c697019f033c23a88d303d6384411f85ff06da3dc449588bf0902244a11fc5a50b2e193c2ad859a83d7033c4698405047e07ac2cd836d03161d2c64341eb924a11d41c583871fee07aa11fc8d3124a033c39a823f183e07aa11fc48311a608fc3c980cf08ea13242b389590d11159e39a8566899324940f5892508ea0e1c41283b68907249411f8793019e)) (q (ReplayFast.packedGroup 6 0x4ac018cf0f181900be00b8bd7190a01740048c31063231cc0e08281181a04ac0178bed00923c24015402f801230c4869802f1926046c0838a26805f10943768108800f0004006800703be00246188c5b0e661cd4623802d0026010c0238c0d18e600f43ea8de91d3200bc8008031195a178c033805f0e363214600888b193500c626a829f09e6321464d83bb1b0d00be6238319063a0acc16d87db053e3212016c06b012209b4134878a800f0024618800118b60c4c18c831d183a001c14182a9054e228c63981df0b8600fc16c8c4700c606c43ea8de90bc6216c65680311909001e0048c310002316c18c8007051a3034021802d0122045c0c7402d8086006c0a740078002077c60e8c5b06320c7416c8c47056e2aaa000c00d084e00340048735005e00042db85b103a63c6c6194001800200340ee81d5005a00bc02b80070566002402c808110ea21cc72a8e9906f606bc04a8c38835f002439a80310e1613546c38c2b012b00cc15e40818bc21ccc39a808080b300bc00681dd03aa00b40008057000e1784399873500b221d4040c0810c1d01660d78095005e00340ee81d5005a000402b80070bc2068402c8fb2835f00b402b87350dea275a04ac6f100ad016600681dd03aa00b4017800100ae001c15f82c105c61cb439987350dea2ec41bd8b9706560dd440988151bb201645a2824f04c62d845d781fd0cba2f042c6405983f618cc844858c800f0acc00487330e6a30946218c4b033e16dc0198687038a17741bd85d5000e017443a887718823954410803110b2313c10486f11f66187462486a90caa1e3c20e856f0915015e000802f005a00340ee81d500121ccc39a8057186a312c1bd85e100b6096c6f4878b10e61a0c2ea4057800200bc016800d00121ccc39a85dd00ae016c12d80951bd20014439837b0d0e3c143c586a91865015e01785dd000200b40ee800d00121ce42a0853b0e66309462180330d0e175443a88791caa3d2442c80570412071402c8c1503962f940d781cd1891072e00b81dd17ee00341bd8c43000200b4189853b0226025c0868a4f119e296482c8df3009205fa0e2c009184a00cc2ee86870baa3b7c43c40958bba096c6f488730e661cd42ea80818d063c92000c01703de00bc016800d03ba075417180090e5a2f4c5e58bdb17922efc1bd81a10bc21a1c2db85d5072621d44398bd11c7239546f4887f01022f1403a82410142025c08982bb000e000403181b110b22f1c1968209053e2f7c04a81cb045e0714115826f02ce1aa41da8bd90b4240dc73d804d179d0716396873516fe2ddc3ae866106ea3ecc40986bb0b1902561968007034207141608273012a0e6433240958c3e187404a42bb80122f242f085d510ea39541208113012e21dc41088731bd22f4c12d82b300622f7c7ab8bc706f614ec39987350f163c2c2b78581091613c420e82631ff909060048bc90e72150429d8733178600dc0d7885917b208240e6c6a907161942040c23500be0732017c1f1192600340ee8c47005a0dec0048c31017a3c2c341856f03de2f5c086805b1b52350c3d8402d83e20774004802d1862324c623824103de06645eb802f021a00cc656888d01023072120cc9319360f6c0f78bd6805b07bc1208223005a0f741e78bce805b00b45e9424181fa11241ee83f484471cdc3998fde83ab0dec35080bc83a700242db85b3186d014e86f8052833303f46498bd7078a321203dd0b3031501be34a8e2280ab17cc34c868104ae1e2a006c07b001a06645f1400d80aa074c1668c5100de323c2ef800918760c6439a8033079600342c885f71982075421f84d51f161c2a0eac00918761ce43998829105e395443c88590baa082434186850ca232e20e9c06f191e06645f183cb001230ec0198cc90bbe16dc3028381033e1ccc39a81d318a20b5412082b303aa1f6c1118cb90fbe0e9437986ef1caa163c5d8863310b109060378c8f0796002461d80330bbe16dc39a824105ae1bdc15d843f1d363a4a16bc2230de62dfa15dc2090c0a0b541e58009187600cc2ef85b70702067c39986f70de210fc414882f1caa3ecc43c81b10c6617541418cb90d063912120c7330e6a2ec437a8b7c83ab1cdc3998e8683a7077402a419983de0152037c31900de062a093c5d3007501be0378081194901be0378cc90e2e01ee65781f100a901be14f90da80ab0154632806f200a332438a8483198901be63287330e6a32bc38f90e31c3e331202ac07b024e323c4578055195e11cc87184ef1949015603d81a5024e323c01d860100aa31940048c3b00de2f8c0198319063a171c2e48cc518fa0fe43ec88230cc6329412090b305b9049e03d812703c232ba093cc65001230ec0378be300660f2c2db8127184616f43d78e55077a06c2093c07b05ae438a03dc2b318ca002461d806f17c600cc18c8735063a314416d82d9053e323c3ed87df0fca39547a483f91aa2331465283bd09e606c40cc85b7195d01566328009187601bc5f1803306321cd418e8055056601ec0938c5105b205a403c8c8f0fb61f7c72a83f9198a06641de906f195d049e0e9805480f70c6418e82db00ee0b7202acc6500de2f8c39c87370a7e015403d8077191e308c0938cc90a060aec26d8b7b03aa43bc1e58edd0b9232ba093c7370e6a40ba02ac0551992049c0188c8e824f) (ReplayFast.packedGroup 6 0x80624b851a83fb03ac0c440e986d203a40c341fb86d206620f3c325216907763c5858483b738dc52441d588ea1612006c00d0ea9074e2498584839b0cf42af8061038a05fa0e5c7010dfa001a0e2d077012e3c4a065c41306961594326815b01963e143b48e2c83830d7c84b41b188c2035a0d7c77f06c21d520ccc18d0016062a0c7c55d0eaa00343a941538daa0bac85d41278cf619e40034097812e0124005411b831a0c340c0410d8aba0d2c0bf80611df606340c58097001500362fb8e3b0c460032085c6230bf2001a084c397018e1132083c55b09561612026c70d0efa1c1a00bc04d1e620e842e9839e8017005c0054101802e421207ec017040503c600b9044817b005c7e64095802e3ea2043c0171f89021600b90588103005c80d407f802e19b203dc017082d01b600b8f6480d7005c7f24067802e3aca031c01701e1017600b8f8e80af005c7794053802e3b92025c0170c7d011600b86dc806b005c7534033802e39ea016c017040100ae00b8432801b005c0a94007802e16b2002c017005500060068001000a001c019803504421814004854106320c740168045053e42cc16d85f908de222c0fa4045805a0c6418e82d9009601141118053192e0f3c63c405380a60f3c873405384464392022c02d06320c7416c804b218d00b618e80fd0c0a014c7ae804706321ccc39a802d05b2431c39b87351c021c2201ac033000e00143028001001a00242a0873706260c6429d87330e6a0c740c6818b03ea011408b80350302015c02c826b04ae097c02e82db1dc20b44110846a80bb002418e8313054e0c640c680d90e5a1ccc39a8aed15d62a6c5578a6d15822ba4542833706b609cc0b6865f021501666f98ad080af0a7c16d888a808b01046fb403380660004003800906260c64399831d008a0aa42ce8fbb1c9201567708520808b000400280330e661b9418c8eeb03b2431a019c033000d00f68398f66806700cc1228243010d00ee25d80398aa22002019c601063201ea003c00500021ce400381a50066431402284d700ad00ce01c8007034a0014000800d001200f46178c7100ae00ec01987af218a0a7c60d85bd03be2f52019c009185e00fc2db87331c7239546fd8f3f036200cc2e68c9d1cea18e431d8055192100f60038005000200f402bc7370e6a14fc44890c480ab1acc5d6403d800a0004004803d0e46309a01ec00700720014000800d034a00ec39185af18a600fc01e80550d521acc3508c5d18ae317c21185dd1c51015601f803d0b5e1ccc5d6830f18be177438e8d411c52318443a85cd1caa317431d8f3e807b1a0c1878c5f0d0a1c7462e85cd18c100e60008005000e00e43668044807300f40ef8038807b06941ef83cb07ae3284641812718e100e60d28bd517ba0f1c1e98bd1024e2f3a003c0050c0a000400481f50002003400483130e661cd418e800721b600d415386e4806b010c016400780020114002c00703e60012019cc59051e3282017c02f00662cec31a8b3c806718ec31b8b70805f2dcc59f863916e90016003800d000200140178bd5179a1abc004873706260c64399831d03c200cc5ee907105860a9c2f885f311460b6c875845480672f543908bcc805f2f3424181e117ba01fc802871517bd0016003800d0d5e000439c873303c200140f380bd00fe120c134825f200a00bc0198c61189a330c64a8cb1057204345298a550c6e28f2019c483006a002418e831305521ccc0198c97021a292a019c0330e2a30f462b810d111a305c334889918a900d60048c27186e1c5461c4005800e00040f08009006a30bc002803d007230da002c009184a309c18f8319063a0f6c1ea83c9000a30a4615845f08ba172402e806d17ea093461a82db187208d415c898a80730024612805b184e150429d853f007230a42e480551a8e3e7c1d48c3880ab00246128c2706320c7402e806d05b630e415c899e806b001c006800103c200cc01a803d00aa0174031805918c6015c62740598066015402e8063063a0c6416d800906260aa402c8c59188a0a3c15c8b6c80b317cc38d805880c7318462682a51985017618c831d053e0b64802405980661abc6308c3d00b601643d7808480b3005c2e087390e6e1ccc71c8e551ed23a4c62982090b9200bc2d68c5d139618dc4e840558066015462c8ca119060fe402e8f3a80ab00cc02a8c55187a43547a64055806601546458c4100af0fe47638f8c80ab00cc02e8d510f5e1eb472a8e9907f217a462683a9198500f62418006806b001c00081e100121cdc1898733063a00d487681db1a3600f445182a720e100f601985410a7614fc02a8c591942320c5f583f900ba00f202ac0330792322c62a8c4117d20fe402d803d820e3a7201ac007001a00040f086af00121ce4189853b0e661cd418e85f305860aa43c587890f8a01541348257006a160422f805707aa31dc63a8c3f007a2fea02bcca1188a327c5ff803d851e040411a8a40806b316462983d5179900c60048031184e30dc1488c0480633ae41478295181100be2e286a50ca1001e0048001001a001c0fa83190316316c017829f115e13c401a8cac805f01dc0d28c5b007a00c4017403d990a2f5c1e481990442326a018c00906260c7401e803111460aa47324031801230c462d8313063a0a9c018403d801230c462d831304f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c2d08c0b1c2a091c668801d0f1d06ce134805a8353016c08985a70b4200540118261048e3e6406a401d83fa0074013847108e613c4526415184da016a066c6371bb9016e066826b00b5052e2a583f7074d033606683f4827b0d043be40cd83a624b4482832b00b6033409e8365084e24cc48d85a1034a16ac0d487070296206a09ec91b06560074013816b12023e244998e43039223dc45c8449089903367708915089224042a886d306a21e6a02dc92703a624b402d8151019a22ec0e9813d032223b41a383930f1504f60a880cd1176074c2d38599027a26340d983471ba6193c4d485b10c6a155405082a1072627020d9c0cd058222ea09ec24f02a1016e06688bb03a6016c21f8149128a0cdc72181b30cb604f20d9c0d708aa04f620f82d71351016e0e988bb019a054410485a70b32069c0d183471ba6193c11485990b4e193c09e832b014206940d1825b05063f240f7890f0c6a12046ed842d1a9a355c67e803f0366016c1eb8f3a84b7096c31a890e84b716642d5825a827b26a431a85990b5626b4370813c84b71b8c12d8dca82ef229445587fd0f5220c20a8c80f019b22ec0e985a70b320054011817706f20ce419e833b019a1944721828119a2035c2308151013a122415d8db282a316642d582d70dc6334c152815105aa096c67f428186760054011833d019a0ce42cc85a70ca20a04147809c850316642d582d70dc60a9468b8d150c6e0a02147c5a70b421a042cc86510576371c0c9843282ef074c2d385a10b320d7c12b84c71c2a1a04000825f0ca2150429d88bb002a06340c5828f02ee3e941528bef0c6e0c7a147c1a5002a00740d180231f0a1244066828f201611ac7d583e907ce07d41798e5e8b670bac3cd45b1834e068c1a382288b5b0da426245a98ac20e7a2d2c5190b01167e2a9813f099d16762a586d51d4620722cdc34b2141165e009800f02d513962568ed8879f15b427241098ac604221b5c56b0fc10a2e09f8c06848b0f3c301422f8eea0912086c2910219083e1b5822e82430d7409041b38b8606ca105c32d0515071e107820a834306840e3458f9dd61b2a2bec7310f3903d624a80f482030d0c08040fd80da03f22bdc32d16a913d619a84f480d706a403545798826125c2374567867e0d84006c779001a040a291c7751fa500d60c5803519a1063e3bb818e87eb0fd448244db8292263226bc30d1ee1131e0d381a90e6a0d8419044c58e6642521a6c55f0f6e0ac47d342d983a6098412c82d9069a131419383291271131649388f30e620d3c1b2844911ee24041ba865f03f241321a6c2d903a60984186834d126615740e985a70b3213121a6c36d06990b6616c8904898b1ddc71d81070ca5105e20b8904894f074c2d3859917cd074e0e988ba87a718bc3c8884e83a70b6448281d307a503ce37a80f2852f0b941398296887f228407d819711910ade2b5843a83a703ec011855d03a60d2c15b86210f023f4c7be42b783a60a441b482b706de074c1a582910b4e16842d584a707260d9434084490e12249c49988f7087e197c6e78d6f0e8e409c17b44a7856e0dbc0e980fb094d12ce28c90bc894f409413742b7856e1e1448242b783a60d2c07d84a7056e38aa253c1d305b20a4407d8369098d122e15182f6854b122c152448381563aa222ac9b9131a197c4e041d383a61e1416041d38aba20342cc81d30b4e0b046a2825f0ca50b6639982d8856f1e0415b4433927a256c32f8966869b259c0ca8a0a85b715742c0429586820a9a0a5c2e305b5052625381490b32005401385ab0346052c7e141498866129c1b78599002a009c2d586e302920d34241829504b60b5460783651c2910ce219836f08aa12cc77082948967129c1a08fc888ab24b4253843311da120c22a834f06a2062c0b389008907166400a80270b561b8c0a4825b0905129e171843311da3b8449689010ab20d444c089148917029c0548976886710cc4768191197e22ea241c2d51a49074617881d088e703ac2508d0088ab15640d481a306820aa4366879a889b1ea4752443391da10cc2d585a10e0e06940d4844d05c60d9416d444d9266246c194881a886710cc224c2e9120110ce2198a171402269437b842313ed10ce1aa84330c0e246a21fc6f5120110ce47688b11bb2064421980eb11c608cc46c4433803a009c0b58188884f1dec7b544258dd63cd2211c5510da6142c85d441791da065449043f591760f4e0cb89208797158432c43bd8ad61d921d4c73103f2197c3ce43998eee3afa1c9c73506da385216ac2d51229060e2b28182852b0a54480438b8a9642b2181c303130625fc18fc63512ed0aee0c982ba86070c0c507863913cd0c0e31d863713c10b763c38cec85b30d7c19f8e1485ab0b5447e42d78ab6074a16ac13f11d90b4645388ab0fde1ea4836830306e90b366ea8ea4858324140c888ec857b055477c42bb92c218dc49c4151802a009c2af8150856f005401186211fa60342152c9390156253a14ac8fd05ca2412148c73306963852147c0150046033475580d0851b1e4471d428192de1b544c1425b91fa1b54496424d86a61b0a122c63d0ea60c3418b8e3b0a7218b2121c05d0ed909063808756845f19d43b941d183a2399a111c07100f2182a110c3ab1e81080e1af8eeb20ee3c4c399833f1a8a1e141be821b0809) (ReplayFast.packedGroup 6 0x1c2c37a8d7e8907197c1748ba7116a22e43d287a90d1e3a943068325133110e621c834d12c6120c263854f13e9120e21c834d12c6157c41c88431bae1fcc26889850c720c9c269811b1c8603ac4ca848311c9134e4c280a11102390c4ca44d18abe0d1c72380b702fe03140d28199132a0db41b28a19174e268a263c2db13a611e41bf8383085210ac31c80a11c8e261221cc34d05b60dfc1c186350aaa0cac6978439114e20ec214843108f202844a588d1004f157c01344a599aa204444744558eee06c4708434d832222f416d8455125e18d41a6890a88ab12841bf83810aba1604282839308f21154239c60d07c11156282855706fe0e141c18833104e13642158171099a245a1c9c2db12150b561bf838305a90d361bf838308f217aa16dc4a508e61a0c16d84b1069a0dbc257891d05b612c41a6836f08e61a0c25284af0726115449a44af8a3216942c3855d0f1511ce23984a5997e0b6a239c4a5126a0b6c25880eb08e6129e28c83ab113911ce1a6835505b607f40aa84a7199627fc4f789a105863d9c37a8505113e402423944a78ada181c0ab83d6894b157416d84b102e616042d2805b132614144fe8a1506b6113216dc49905b511462af83471c8e112604b817e88730cac2aa814285b7112422882db0872157485e44399dfa258a16dc451089210e416d445586aa113216dc2db11c911462248451126a38444974451869a0d5428c8505123a11361c2838108a1112622485050899114637986070ada4142226c34d0586245a0a1c37f0706120431a81431a5d112645e84391dfa23ba21fc2e91d4910e60c8834c882f20247f6434d869a22f44ac890684b7096c42984de87132774435897a869b0d3424c890706fe0e141c0802b0efe06bc375838919a6161c2a2855f12a6141428c895720ee0554271885112c61b4c42384ca87130e240d786eb0efe161c2828519082e05547c44417882e0fa448b4417870a0e04423885109c624721f4c55906fe0e1436984ca871300ac497434d87d21264483892f01f6105c0b68337122e10e42c3833b0b021e1c29b8539069a0e242b6892907ea27747708f352016390c7ff44398a0a10ce2ac837f070a08cc3698eb6882f054447743f586fe0e0c24082d487e3157c2c243e98932241c1f3c55d0f0a16121ebc38507021bcc273439f895e16921c9c91d0a16245a1c4c9ed066e0dfc50a88e9090202a4216434d8e5e0e141c185511016411a19dc55b09490c7e80587671e690c0e2ac855512a10bc631a8f1885b3251c3bf896885ab18d42f542c386fe0e1436985511d6e3d9a160c6d30aa2132a15dc367031d0a9619c8ed68523134429484d2851f09e41788fd90f320012140c64b0eea213a12dc383070a2022127c5290a4e1bcc26e424785d20b9c55642438aba0e7a11ac08503150826193837483f7152c14987c28017104c2b1806703a60c64189818b001605fa0e9c4510a85070619e81c0839b0d2c83d400d86c20cfc2b0800c8397124c37441c58926056200ac5cd0c4a001a006c015001906ce00a8566806b005401a4097802a025a0d4c0150485042e00a810a824f005409341a7802a072a0d2c01503f5066600a8198831f00540c741a3802a07120a8c0150399052600a8388816b005405a400b802a002a080c015020103f600a80fc81e300540784087802a021a042c0150109020600a808080ff005403f407b802a01ea036c01500d9048e00a8fe280cf00540334063802a018a02ec01500b9015e00a805680a70054029404b802a012a022c015008900ce00a8032823b005442f402b802a00aa003c015000d001600a8004822f064453240e186b63792060c1bf1ed5016e2ae84b51e59008e1a18f60803b07e481a4015802a054402d8023003a06cc060405b802a007402d81b302a2169c2cc82610ca2045c060c2d7082d02fe0608563004f03ac08d40238696129a00ec05b02a2005400e80fb0b4e16842cc81a5034e068c0758e43197e3dc4340830d094e193c0118303017e08a2011cd571a42371c02f85e7046a038200ec1b3002a054402d85a70b4216640d280eb197e3dc41b4868104c20b64328830309b6355c69082351b8d005600e805b092e005406081a91ee2016a00ac5a10b4e0474123802300b600742b08201092e3a2c39984130b32005401385ab1f62402c2608438823b016c011801d0ac208043a687331c29008e02d826100b609640d98151023a008c4dc411d80b600742cc85a702a2194408b8148804706cc02d801d0b32169c0a88651022e23b44b889bd0c6e008c78c4117892e03047fa40238b32169c0a886510366007402d8117130626f47ed80231d8232fc3c7411791561ea445387a50366016c08b81a5034604744b8896d1fb63a9417181f50c0a1a2c32f8cbf131104762cc85a702a219440d9801d066a008c76087928047229c3f7805b0142030444084da803b016c13481510046016c2d385a101d6390c65f878f0d020072011c023197e016a011c1510246047408b81d30b3616842d38291048e0d2c02d8599034a16ac0d180230f221284030834d1bc2044c7d6847103ea0fc416141d382a2016c16c8f70803b128400e412384c2016a08ec05b0b4e16641308652822f054408b87330246385402d811d1c560b62091c4d700b5045e02d84d70366016c08b812302a2)) (q (ReplayFast.packedGroup 6 0xaec1eb82db070a0e044a5850905210e6600a82bb06fe0e0c214842b0c6a18ec050806512ba099449d42d985b20aea181c2d503aa157418185050b050c0e15d84fb0d9a15b41eb837f070a0e04265884710a20a4625284de849f0b540ea82bb07ae0dfc1c085450a9e154418182d712a227a46ff84fb02721b34148884710a2093a181c3d70aa2153c0ea82db0a0a14242c389d31296110c4e142d581ee0c0c16a895686070f5c2a980f705b627240ea801505760dfc1c28515060627fc2ae84fb0d9a132c426883707d2161424f89fc83ab0aec1eb80f705b61e1416a81d5098e27220eac01505aa075415d878507ae0b6c1cc894b12c614242a883048733005416a81d507ae154c1fa41d585761dfc3c283d701ee0b6c50189d7143225a41f08509046612a41f4401585760f5c00a85530aa207543c282d982a2258a0eac0150a8a075200ac2bb07ae03dc00a82db07321e143bf84331406275c1f08a190a12121c23c82c10da623a44f6884b115a22941ce82d888670aec3c283d701ee0b6c21989c913fe0c0c241443387ae0fd6285830587ea0c14226439988ea0e642c282db0b0e14141eb855d0abe274c219894a873311d42c283d701ee15742af8399098f255c18189fe8733156c23a85870a0a131c00a855f07320fd2263c55b057613444f6902d098e256446a44d188f211ec15d84d112b223a2268c2bb06c240b47b888de873305b44a8847b073112a66ec883287af00541eb89ae88e70b5c4f643d787ae27e473e877f05b603dc290858708c23c4a1ebc47309a212a407b907702a205544ab83d71c6622cc7219003127d134600a89ae895303dc2b6848382a2255a239c015135e11cc0b680f720ee05542418559040624ba252c15520ed120e3988385070615b442a83d688e703dc4f743f58e620e141c083830ada1bcc7bd425b8e6215b412d40f78576256407b88bc823f153c215811f09990fa61bf838108e503de1fa8911122e12a415d80f70a0a0dfc1c284830a9e134442684cd0272079426983e90949134e160896289a312a415d837f070620ec21580a10152019447744838a9e0aec07b850506fe0e141c18d4509f618bc3668482898f11ec24389e289530b6c48583f508f624421fac91701ee14141fa843307ea1294497884d106e0aec07b850505b642e41bf8381121624a42438472894b154c15d80f70a0a0dfc1c284cb0d9a13ec49743f585aa23ba160c37f070a0b0216ac1510577005448341438ab612a42c040f78576054415d855f002a03dc15888ca81ef0aec2af8581093e00543db89ab05b6269c15d855f0b0211d44dd8143137e378409c80f7135d050e00a8e43131e157c2aa81431b720b541918973132e01840bf9013016e051402b808085ab0cc40a142bb802a241c16a87b707e20aec3e98929125e0fd448842bb85aa1edc15d82db129625443e9895d094a18bc31a8d4512c5129623d837f070612942144457a122161a1f0c7870efe285216ac2d507c21f4c46f895d1a22284416d84570f0e27cc26d843287c3005416d8947134e26ec26b89bf135e0c0e28a843285ab1edc00a82db06060f844d388cb13560ac423c855d05aa26fa1f8c55d0f0a160a1f0c95911790c0e00a8302873305b4181c8c112b2251a15dc5450b06005415d8785128e155c4d542bb8606258c2ab89e8802b131c3db82bb002a1414268891684b70e141c0825a85770aec263434d8a421eda15dc2bb0f6e0b6c29042bb802a23bc16d80010d0616640758191117903de306837f070214541f08833106a1364444829105761a4200ac34d12220b6c1cc80010d06157c00a836f1ba61edc16b849308261e2c2a18e4b1c56378477d812f01720014290868306de3b0c07b826e87330e4c1cc85ab122d0e661cc892907e21e0449743f189520fc21ccc34d13c627a43c08ccc802b0d341cc84d30b6227a47088475002916c61cc834d0726276c2d5c5150585134e1cc834d12a232fc0c888d4898f0d344884399873214143db43998732131c2d5892e898f0e64263892f117a12ac708439985b611a40e282db08d21cec1c983990c1a32dc1bf83810f6e124c65f867b09a6121c6bb88491b3111a666884691fe116ae708877708850e662498cb70ab6160470883988b4f015c0c445a19ee61eda2ccc4130ab6150c2b384931d9e072c1d884f7088a1a042c986231d8216e422545678826156c7bc80f91d9e072c33e907d09ee00042a1434d869a245a0d2c3471c8e02dc0bf80c50349135e2ae84d68a530dfc1c283a70db63ada1a6c34d09cf245c16d85151215136e28a89cc89af1e042c143998a0a0e62269c8db058623921a6c34d12520b0c406892e89a3131c45e892900b60b0c49744c7832223ba1ccc9f30586284215dc62f0d9a166a00ac34b0e66157c16d837f07020e643bb82bb0ed2213c6c08d8b08ba1d5c2fe86bf0e1a005473544838852047c26544398eee36521a6c439069a0b6c241894b08f211544b48e43127e197c306868f110a375c5d38ffb12863b844ab445588aa3342241c439021a0db449a84391c5604341b48efb0aba1a0c1b782db090609bc15880b303fa015c2904483887204341b4841d05b616ec26388f91c5602dc086836506da3bec6f0855d05b6120a263c47909022342241c90306fe0e0424181450202405c040816500f2) (ReplayFast.packedGroup 6 0x85605586390429110e2218b04870b03241c244cd97721bd45c144cb8b2a1f72263c65f03f215f444f44a99c322e9a215c391085510ce1aa8432885321041f5cf2910cd0e2e05c8e30869b1bac15d424d890e40c211dc2fd01c1070e58481c1145a04840e18af1032229cc11d8b0b06aa124c3db83af156a0fac57d423b83862bc46688f89196e01c4583807b156a0e2c0e18af11ba62a2c31b824c838715540c88a7304762a2c1a381a507ae070c56382e90f361b4c57d423b9b720e2a0d2c55f0349005600a86ce834300540d040a381b2028a0e1c35306a22c845a9834707ad04867218ad70382048416e8a2d15422bc41328db9151504860e08ad715422c1c254855b02a229cc78980d908522c2c1a6865f06b60cec2828afb04661b4c44f88a51bae1fd442587b9174e1d8411d852f158e1bac0e1859f02422ad2214ce7d19a6196c23a8871085112a65508a2d15e23c4c06c846308e6196c73e8b0a894b18d480a44838efe0b5a239c65f08c718d4240887b0d1a0bf417c8de286cf0d9c22bc77b1fa911363d987711a450ebe10b807b0a42002c1d786e888930d0c1eb41c183822c12105cdd90e5e421c750852d041507060e08a2d0887065c56b443386a62d92218ceaf081d0ff620d901e8717390c55041c1960a390c5848a2d07161cd455083fd14e607045788db90853097c54543fd832628b2026cfa300990e2e5848a2d15422c2c1ad819314e610c41c58b070cbe0adc1fe8637085110c619e835f08fe2bc47188563031611240c6438b8ad62bec3698a4910c637641c58265151510a65788dd315151096775807a87fb15ac6a543f58daa16ca1f5c2eb0f3d0fa60f2855f0e6a39f40d78cd308b21b142a143e189ae3cbc29043d78abe01840bf804906ca3c2411a43ad9bc2025c71543a1851238643e1418f8692063a1c2c56102b6104c32685430d823f3c28d85d31cb6004c260438386be1ccc0e081cd031903f6325815b0ac2415420984951fee3a142e980c900da03f47d883ad02b10c16195887a86070d9c38282ba802b00541818195120e0e8400a830303260d7c1828f7111d10c161828303070a0e0c00a8eed11621f0c4818ee112390c1600a83030a9a143418243a1997e0054181819311790e66075857887270d9c37f8772845f19ac11743898756104c248846a87031e4c04e4015802a0c0a110c491082608842a18109097e019a17fce09052d0b561d980b882e30d2c1cc876902e2060a05cc0b9018e001208fc5c70b8a166a01ac36d0069005608f801483ab10943b1411f8a26245a032c109001703bc0054015823e23bc03283030712247400a88bd0ad6065c483835f1e263bac0c5891702be075447f807b122211fc29582d4802b005417f88f506ff0d1c23142ff802a266c488854b0ad61cc41bf838507020e0c40f863b0a56227c453847508ee202c41d890b08620eac0508c8118ce03ac1fe8124802b15ac3ad873112b20054028891703aa23fc09b80e3031206340b28057062e05246aa40158272005448b42c381c60624161811a802b1cec00a837f05fe1e3463d4389823e2474477838905b624ba1c4c92f00ca0c0c4778389120e0e4c0cb8e4b11790e6602888a30f6a166a1c9c56b0e6200541bf838507020e0c1c989110a9215dc43088631016209c214862f0b363d3c6378c6718d60fac2924393922211fc16c88bc871337844774303802a248a17fc3850706154429a837f070a154426641719e62166a032c11f11de01940b8892e85b73c4c1af8e2b1bc2025c0c5417182e223ba16cc56501d6062408d8efb058702cc02b42c18aca06ca032c01500ca27ec501854b058626c41b08eeb13de0b04369852910962674452807b1d3e0e244ee863504ca27f2161c2c313dd019649a806505b2075448b42d9922e152c16086d3109622948568cd11f12057c47f82d591ea0b2e809806685771d543b986730f25019600a8a0d05760192107c20f0f250aee00a82bb205a281215dc015057615444f842bb802a27c400a82c10da6212c45290ad0e7a25f431a8dd313bd0a466fc881e826f12fc0af8145026d093e0aa808080cb01944f840e58312038e07280e3000907562a88528823f23bc00a8923023e151c48b411f802a248c2b483850702047c375880503aa24bc1c1838510a61cbc40482ff1bb20a2448b41d5860a05c60158934823f0c1449a8f8902aa0db400a89230ad20e141c084df1c6621942bb8cbf1fd622f4244892881ef039476940178696159400b818300a23d3c1d085cf0b35019600a82c3136900ae7c48e2b1bc2025c668401589ce00ac12781d5002a0aec1eb80f712d2157c0328dff014204e4239837f070a0e0c08f40f781ee0b6c29082bb1cfa075422b402b87ae03dc16d8171139214540b880f70576093c501802b13fe0f5c2a981d5002a0dfc1c2838305ae40b44ee89fd0c6a10a441e82cb1096267409f84cc82e3093c0ea82bb05b60a444eb8e7d1e2605c4282886e85230f5c2848171849e24d415d8f1307ae0e0483b81550aa60b6c1bf83851cfa06bc23486eb09c6214c26c84cd08c2075400a82db06fe0e042c28d770ab605c43d98d0884b714842c3424f85760f5c16a824f02da154c1c98509094a096a127c1d505ae093c15d830305b20a440a889508523093c16a856d05760e6441c885102a2))) (q (q (ReplayFast.packedGroup 6 0x1cc416941d783f2075a201ca8f103e2c4a1c1c6350c722a42181cf1501250b4616880a901562c62168ca39146d0b0e28b8d12823711f423f8a308087010c08d82c3032e06545148af7153a29bc66580e315862ac48308aee8587046c0218197032a28a416c8a6e854b15542524043883a010a078cd3101e1048639d8120846b25641c1423186ba0a920e8c3650469071e1b181d081e70d5c07941bd8e5e071a072c32705a102ee06c80e081230d4c1a88b4e8087046c0ca804308fe11dc0488a6d144e3b840718cbf05b22b045578aed03f62baa048c1bd008611d423b847f08fa046c0ca82c30aea15cc770809101ca02ec53c8a7b14d208c453841bd808611d423b847f08fa046c0ca82c320fe3b8418181bd01b611ac50f41bd9dc203ac16c85ad0b3229945348403037a298a181ca3505b229ea161cae914ee02ec51841a78eea08bc0d3427d8c5e3ef20d3c3450b56011429b86670c86014c0d3827c8237010c2d383030b3d02ee07581fd0b32046c0af80bb0585167e7708ad315ba167c56f85b1157e1f0c4588dd904ce207c54145b195a611fc51243038b4e32fc04880db04dd02462b78303076e02447b545a795a63b842d3804308ea11dc23f85b101b63fa452c809117e607341d590a68b6303ac7b8830d15a216647e885ad0d2e38ea2d6c0eb0d423f422d5c345008a1d422d3c0430b3f2b4c23e8ada89b718d4843449d8a72402a1dbc36d01d619cc25183b71fd511ae51181bd14390c5e5328aa705e22a92148c3450dbe199a114c6391edd06f617487c3009f37540f44043837a065c770829100862a7450f8a970a923dc40fe82d901c60c340af8165154e2a5454f814905ca09cc687404385223b840de81970086039451485491dc2288c0158a3509a20462021cee1197e03ac7b881fd05b2038c186831702be05940a48d5502f6015c0278043024a1274251846b0ad6136c195859f1ede26cc317863704522a1a2cfcaff1572418456544db8ad62c045758b1309b63a02235cacf162e2af48308b02852306f40ca8fe9197e29ec53785491dc229a4788811883d30c9c75240e581b6287c5118a1d145228cc174832b0521038e09b80e5017602cc07185a681cb04dc15b80e500ae038c04f41bd9dc207a40de8cbf15bd0ade1a1814702f507a60de81e90a9a15245cd82d9165107a60f48abe837b06f451241198ad604620dec091037a2b4c55f8f6b0a922b7c0f4c56b0f8622dc41f8f9b0aed06fe37a8abe837b036c0cb8a8315a62a6456d8639056e2b7c6688fe9032e0734541818395a62a646dc8adc82170ba454b409f831a0c5c04f811a81e33c54085409181b615bc13786a90d421acc2cf81bd037e103c3c68f4703d201a40f780911ba23c0423580f108363fa4858818281230eac1d8809100860ab418d8faf008906f67f480db04de1acc35085ab1e02374417b859f0d5e1aa42b781cd1f4a1e341868feb1e0e069c2c481bd03ea011c37285d88b573fa42cf83ab01b615bc0e684690f19167e06d826f0d661a842378631083606341868fa71fd116761ae8c188a031b5c38285008b330eac30545898316057c0334511953e144454d45538c521a0229fc53f0d920c8229ec54120160002120c67b048114a62948f6c80db01b41d8852c8a6b122415b452f9dc2288a0ffc1ff0b5914b6209849508d514a62798f888a133cdc51545039a062892110c563044113f6015879281bf037c2cd424789c6091c1758aaa89c7091c55f44d18a2628aa267c6d3099d10d676282450d3635da1d6c0b7075910be56782e51579102e03384bf086a13f21fece650086102a1d6c0c500ad027e29c809e86d310d4281434d816e1342165c513160509561a38537097e1f340bf80c5029d018e1b4818d0316057c0314129945603b6289847d0a921b4c31a8e9f114a229c454884b107620fc2bb85310a5e10bc659889281b73b8427183471ba60b2c1b481ff031a062c07683ad00ae0314809817b0f9a013c29d82290642095409480da8597097c1a684e31ba63b845128a29144615241fe8509146a14a41658a208a5328ac0158a3320c2287a1fecee114460d1c0c68189062e057c0b28a2b07fa001477d80c5202628cc0bd8a210db604e413982e50b1114262b58ee114460b2c5108a2b0dea144c11644fb8db2225a1a6c4e31ba6065c569847f1dc22afc1a68cd109f62b7a1a6cdd315a63b8455f850915be0db40158f9b05962b742b78aad048e0d342ce450988fe13ee2b587c3116e20fc5248ad4805b04dc809808100ce059402b802d07f90b2e09b82ca89cf00a423e87e289c7097c7f4423b8cbe08ec75244df875e070c3c28a2d08862c140c98a7289b739cc014448b8036003c0a741e38cb614f2096c021025a078a221c1c30aca0ebc399835f1bfe3bec091ceff02450ebe51684db0386110c2458e2b075e07348529069149a0622245ca2d0916136e56b819114e5122e0e18443069228b46f0802b07ae2b5c3858621021a374c5838af115422b1c58584810cbe2e9c37a82e9116a1e94346868f0c5e18342cd8ae5091612646b144d3a0761fb21d7c413092615743998efd1bc23bec0e983af029d04361b4810c88633a14849407f88263a1403f43878c92166c610834b0ac212547a984130fda3a142e9806d070e10c40ac44d1818a0012221c4431459) (ReplayFast.packedGroup 6 0xac400c8a81061a14145428ba705d2090c30688b30d9a0502027c17301162a445538ccb197e2b3458b8ba705d2013a045c173087215742508ccb03fa03ac03b801901162a145498a7d150211e432f8e1a811705cc2ae84a1199607f40758077003210e4158808301162aa454b85210dea13cc001408b864e05cc2ae84a1199607f4075807700323dc418684390562020c1218d950e6614847b9815f09e2059420d841908e2001478a8d310bf6024c373808b024a377c05082e3015500662d280190b2e03540478124815702ac440408381063c8c2378471083613c483e83f30b2e035409240778aba03ac0fe8ccb094205cc21c82d91df637847a58d35025601e403b8d3308da11c420c8f150aa6194c2f7859b1f02426a074c6d31c0903462a78416815b14142d28ad715aa1bcc30384bb082e22cc2088e3306c611b2055c81903d1026604c826b0159026e2de821281332bcc04c8b0f0aaa0a440dd809b15b22b241a8900d13022bf204dca2f0aaa2b647708b0501a22c44055809b151903467708b0506ca28bc2aa8f891dd605740558a8d068e0d340bd8afd02723d9c3698eb51c0902ae6dc8e7681372b641aa832b1036181c1fa82e311622adc6ec8279060e3fba04ccad9015a0264325826703760a0477d8de10b362c4436680e915923f0414e81ff154604e41298813102a375c3fd81c9052e2c140168ab681332a343998ad9015a2bcc14881bb145e0d2c0e68e2b1df615946f080ab214a41a406881390132026c166884f1d7e18bc3668301156e3dfc8158fc11a3a04143558d64859b062434f8a4c852309b4056c0ad04be0a4207fc5550c6a11cc07f82a08523390c5868af3151a18e40568aa3052228bc04e8481015636e458787790b862c42148c959015b390c05681bb145e04ee09d88d684a73a9417d8325156e00b40a28b05057a020209dc4fd013902b60568af3197e2b645868aa3162204ec5868b1115462b6453a83291996094c80682cc8277197c247813b161e0cac4d983050ada11d423c8b0515ce03ac2cc40ad9c862b645468327161a2bcc55181f9015a0a44588865f0b8215f45178ccb15910a465518a8d15e632fc0dd8a2f005636e458740ad95b20c9c58686390fd2227c4408291014202b47158a748bbb29a437d8a728bb72b3437d8b088bb31bcc54545d78de629ca2eac6f31611174e535855f068e05fc2d2813915aa007c1d7431184662b52102c311040a3e9a0a4c3431ea205140a48180882f1cc425d841689d313a440a45c1815618e42e08a068ba30cbc68f425395b20d543038b0504a63b845518ba71591173e22d8f728b9b1bd468c45c38876170629382a08b7f332c55f45b5896212ba2d5c499095d169e24c85191fc1145e53d8513832228d227cc4790902289a275cad5027e2ab2085c10b1531045e54c8117143d116622c80ab0152298a22cca1b015a28721f4c77f035e39f439a855f07d21c64669845909d513a66ec832b05122bba0c1ce4303050ff60b98aa085232c34587895f15b1081e7b683fd0e1906a61b68f891dd63fca096c12d040d01763ba822f0b5616440d440538dfe01740298290808b1cd41a28f7f0ef2040c1778f6d0c561c0c02e8045052217447da41a98cde06a2059c733091e02ca251c7830c4d11ae4ac81c287fb035c3358e571eda0db439a86bf0d8e2fe419082071f260ff2202c0eb094607f4318847100323d4403c808687fb0064222436387461372096cfdd0259084e1b68eeb1f12334439a833f020635ac7ee8404825b418c7c840ed840a03b2074c36501bf1ccc2b28efb02463782042c0ef010902ce7158efb01be02cc04280e88203390c58e40df9c5602cc6f0834b0aca0d9407b8149020204b431e80de83ab28740cb8a8282530c9c1928a3a8087390c02140ed86c63b5a046c47d0a55010e02181d506c2023423580db0b7a062c789815f153a28a457b8bb3150e064c0fc833514de40b457a8aef091218dc3698ddd09d21d1432d85890c0a18340508773056e2b847d084f309f20ff2046c1d5008611ac2d3833d058240b40468aa70a2e2a92046c0431e263b840ea83611dd621a423585a7205a0b0419e80db0b7211f40768639025228cc58080ab0a2616d4176888f0fe216241968cd50d22084c55d8aeb0c0a06ac17a808c81db2a240768a90825336e409445a781b616f42d980db0ae6169c25245bd86c2062c0af8f130e6a0cfc3bc8d6b02061d547ee86fd1911169e2a483350c761d0c6dc88a714361fbc05688808a2307e43a242ed88fa16d43f8888083ab0bb40ea8af885db0754021846b01b63b845148ac3150e064c53782db15ee2bbc19a83a083ab0bb455482ed0b4e010c2b5846b01b610747708f13152e287c53e83590326299419e82db1f4a2a9c29b881f0a56227c28285111bae075228bc0ed153d0bb62d3804305da0b6c78980d90b7a2c5c4ac80db0a2d16f616d895901b616e401488b50ff2007450e8473152116e65898a311b722a3a2dac549107e204465a42ed808616d42d3856b08d6036c2b982ed14ee064c51845b7949229c22daca7b0326256451a42ed88fa0bb22d9ce95143d16b653381931441169e13580428b3f29ec0c98a348ae728740c98a628a2f2a4c6dc8a34894b29e40c98a3288ef15ac3f1875e88d72564021441d88fa11fc52342d386b6)) (q (ReplayFast.packedGroup 6 0x34605683af1dc20d5472180d114562a246dc8a9e81a3155419586d31ece22ac3d480d10f36042c1748db915010346511843f143d02b61aa832b007a181c05688b9068e06943d483d7153e10fc56240ab8aaa2c0c06886d3075e3b845678351015503462af855516061b4c7b388a51096381409c8d2302fe3d440508347157a2a4c175863b01c9031621380c5093e203451980d11602157c77e8ccd0a0a035477085a5159a2bac22682e90dea0e4423d8d891ab21abc7a281ef086903561aa83af0baa15b4303822d11662aec7198f51028a13840a3824e818b2c5c28b80b78e6615743c086211df638ac1f084d70b0a073421b8f73031100f61aa803c815b0d5430388b11bb23d9c40f8a8881570ba43cd409183fa03ac11186311a7a182a041c26d000501f637a8ac6802f404440f40038132000c00b8af515a601f4514819114de2b4c2af8e47034a2a741a383d7158605fc05b80c503320db457c8091014501f657a8173153a0d4c65f8ccb15f2028c56140178132000c00b80ab15b601f456f8a250902390c54c865f01fe2b741a48083075e3b8455f8ba7116a1e94347860d0b562b42041c55d15be0d6c56d865f09021bcc303856d116222cc45a843b09b238cc3d187f90f4a18bc34782430c1a1b345688499217a2b54282854f09c212ec26e8727010637f4184823880fb2b6c512848119a23e241b680d902aa11440c78a6b15ba02a431a8337085a0bc41c7889f114e21443df883b0f4a390c1528a990a62118c66a810f0cb6016403e8f910b4e1bac56a84e1075d02ae00b8099000616ec5358cbf15b62b7c2ab816d02e62a647b881fd01d61284665831902aa2afc0df8ba7116237641788add0aba365415880ab0b6a3b0c27884f315a2106423884790c1a1a042f78daa8157141456d8adf15322afc5d388b31c6606fc1ad8ad70e1615b41e780ad0746035456840178132000c055813d002e28c458a819114ee157c0d28e47068e05fc55280c507ae2b2c17480e9160e00b455c832504e63a94079881281d30ba440d82fb064a3be40748ab8802f390c00b83af1dc22d5c0868aa9022e2a5c085855f1c8e00b437a83ad018a2a540c4818b064a0c641ba840b153e205c28287a3091904367218ee116ae043432f814102ca028e1748ba711721ea445a87f91166200c37a8ea505fa0bec81a80a3058d0506770855f1c8e00b41d680c5048e0bdc0c4818b01020c640e9840b08b6119c28c84f91ac104367708517159e157c723802d05d20eb40628255157a06240c5832506323a9420583691606205c28286eb09f5005e72180171552045c2af8e47068e03141eb817f152e042c40d82fb064a3be454a80e982aa0514040401786a6005c303856d11721ea4074810d02820ba40b2ca2302bf0644534414186a6181c45c87a90ada206c11d82fb0652036453482bd031104361a98607116213642af8e47068e02dc062817f0272066418a810d05c60ba412384c3158a1b342a78e04821b0d4c30388b90f5222cc719856d0de6206c11d82fb01b206240aa8ef909c22b12074c65f06ca06340c580d908a208ec070837305d607dc4d980d10e660d247bf8a210322299a00bc4d51c8628d428b84811c8e0d1c1eb870b159e0ba437b80e906562c5c0a08499002e2c0c290820d15d903a656786f705d213543858a3509020d4c75288151bb234bc58b8141093203a4287810c8283358c113904305ed04f6130800281ab11e430680d508e10436074860d10360dd456788170dee41e2074caed058a206a06ac3031b5502ee515819114e102ae04c800319a23e24228836d1ee202ac518819114ed02ae6688f8908a20db40c78f7101a215541958e4300e218d469788a5114e22ac42587a50f52335402c849901560ebc05d8191083e2994538865b06a63a943698f910d860b8c1748e0503b2299c534813904fe0d0485540bb8656287c05d8ea50272142417182e9144606d418d813c81a329e40c88a328177126405583af01d228aa055c5a50a3214dc29c831f0b0d020e2828adf095e2b5456b84bb203a0342001c003101d01de39d85b91c862a92013c183144900667218a9880070264001873b02e6006457a8adb151e2a9431d8403114e1fbc75480a1004e430a00cc09902e6000c00c8ad315062a6419a8cbf15be26cc3e7856d08ea11e456b8ad101d6129a00cc09902e603ec001832b00ee2a1c54e863703f232fc57c865f00322b0c2be87e91026227c75484f503d2210439f803703360fe472a87d080ef0264001832b02e618d4697889f114e22ac6eb87a50f5232fc03b8a9314fa0d5432f8b871d4901de1958d2f11561ea40b9873b0f1612846658f7103fa03ac223858716ae0c5418686310c16088c1048d3109e20b8c1238e5f10ad000e0018adb162601dc518819114ee0434137407795b601dc0b98439162a2a942ae8a8f0942332c7b881fd01d60ac40418acb061a141412182e90dea1b3481481e88117390c55340038006203a027c19114f5000e0b9800315a62a1c57b8a9d064e10e41a981f915f2197c00c8ac30afa204c1748208803305cc54e8ee106ca2bc40c6856d0175000e0278add150618e40b9843915be15742508ccb03fa03ac03b82b1010606fc00c83fb0005013e027862f070618e40b98a7d08722a4c2ae84a119963dc40fe80eb00ee) (ReplayFast.packedGroup 6 0x7545198a2b0306054451881c1018200f451a41518086085c09b804300ce09bc24a8ecb0d2e05420cdc2b91c0506660e481571c05063e1fb84da83070d0c27f8637113e229c6eb87ef00523aa451a80a11f12334415b817b0256019a0b2c547160105462b1841300ce3d4c16a846c8293065c510412d8e6a39a4096832082631cd41b680d71eda33440988f88828309a413080eb028209b45cf8b6f168601740018ba1066233445d180bf1c86332c5968b5b16f2131c4204141956e0bac1308e43000602fc192805d02822da475288130fea375c40a8b4704da2eec59b816d197e2ef400e82d31ff603645db414184c2390c136800302920b940a88165017e05020b2cccb168105061b882e5064a05940a0816d19962c9a0b2cccb169505466658b84829302fc02e814916722c6c1a98e4d07e90526192815115460d4c7528149102905465b383530f3e2ed20a0c1f90c6e1cbc0a041498c6e07e4105414182820a140de8d2a82831cbc667828720be0842098cfdd026104f634b86a901ad044e6788f3d078e339207fc11319a1030e65f879080bb017400140ab8186193407f405d8ac20174061864d0401017613680aa80a71dd4029834501ae01743378206824f021c6f040b5a09e02d208ec44f023a1d5207fc561040102ae4ac80ab15b103de2b080f681572c340558a8c81ef02dc074c0eb092e3e6407886e88157390c05540b7868a0a32055ccbf016e3f9c6658aa316222b241d480aa818b104c82784970af21ba407883b3018903462b087330826125c7cc86e9209e0ecc05a8ded024e12f452f40c5816a146a05bc34b1ec2000a017c56501ee0524017405d8eea09040d34053845e1dd402e8df10e06014a057c32b05ca082c75e40ab902610fa054c333140d02661aa8b6a80ef061434e828a805f213c0578ebe8007026400180ab005e054483b8ee100ee099406980a9145229bc5618a87014e02dc57c87870fa613cc2e640a982a201dc13280d3005e3b8483b80a908b21e1c24f87d30a3213cc0628d0d1a3211ec37a8ac0818b173451140b78f0e06bc24f80b681530544816880d018a2c5a03bc02f00ee2bd40548af91dc22b0c0a88a6f20ee3c4c721810b153a2bdc5d388b11bb2210412f8a86815341dc0688f1280ef00bc0a88f131dc203a47219077021604f40a080a904be01da054c0ff14ca0c5c54b80a9113e229c1ac86f51bae20ec3b185310549050653c8b13154e155c05482a104be0e0a09eca311436288c5198a1f0c6a155c19b84a90e8503a678980d920ee054472180d114f62c5451a8aa902162c5c19b84631bb6196c3068aed093203a2085c7330aba0f9c2e783f081a339f40d7877f08c202de2798586805f00bc05b8af115de41dc132820302aa2a1c57b8335205a043457c40b7805e034414d810b04ca0dbc0908e43027a2a7c05b8a88827b099406a9077022f0554086c56d0de6138471a828882170a6c062c265205a390c549863b01890346017878701a2042c40681c314662c0453c80a920ee05541af856d0baa138442987cb030a2e0455d410b840640b458b40d1853600be101802f15ee070c57780d102a2043c53740d1805e2bbc1018af703862be41b081af0efe0fa43758a6f066e0a2428586d3114a341442582e305160df419c8ab0805f080c0e1815101a228c457f8a77162641dc0aa802f162a03ce2b686f31ca21382017cb1314ee2bfc28580a91c86097c01740d18406054408581c301a241dc0aa810d04a21954069845907063452068c20302a2042c07985450a76070c1af8f1320ee390c77580d9027a034473e81af0cb61bac08b8a2b08c62a7a08bc6350da6045a09eca33162e29e424080a91cfa118468680d32116089410c816b05920df208bc73d114a212c3d18e05105a0b8c1be83230672107c284410b8386042c3bf8b1515fe29dc589810f8ada12ec28586d30de60e7483b889f02aa1eaa085c10b20ee390c0aa810d8ada1bcc08685550c6a043c27086d3138e214a087ca2b01fe2a7a086c6f30ada2c0455384e102ae1ee2085c77f1c86034612f80d081e716142c184990a4103a61d58f010b49035619b833514c503461c18b17018b15545818a93155229ec36981f9141102ee198833714cd02de1ad80ac81572564001402f805e2bfc5388a89153e0e0c178833716bd00be0d786eb0efe0d8436980ab0da61954682823305c622a41be87a706720614372802f1b9502ae532855514ee298c1c18510810712ec26740038132000c0558ad3010628942138adf017602dc7708abf0c422b740df80c514d602a41ac855515aa08cc44f88a71bae20ec0d687610a62196c0688ad108f610aa068c49f093a0e7a062cee1157e15540d28a99005a2ab427185328177109c56f80b70c422b741d78ad30aaa127c7218a9906b6400c4588dd901760c4453540bb82de3bf42e98520803f007c56a40b79506203401340ad847a181a055c0030132020c0558a29032229bc2138af9016e2bdc1958355015a2bc47708ac305d213a41ba40ad807a2bba055c0c5015602ec3698f67113e22946eb87a3084e145c1aa803d075e3b840b282e90dea1c9c3b085050a2a196c24f86bd093a37ca055c0c5084e02ac24f80ad075e157c2aa8efd0b4a141400080d11c8e0eb40c48ee1005a091c12a83690dd642ec0a986d31565)))) (q (q (q (ReplayFast.packedGroup 6 0x2a6200fc03712b2007c0178aac806f007c017803700d616b451080db08862ab46e982c1205a2ac40d28abb08422aca035c01f0b5a007c510802f003e00dc5568a7f067a0664160902d08862aec55c8ab30ad213fc24481da806f007c01780370b5a036c2218abd144201ac55c8dd30a1a1bcc244865f1562152423b406b8ad22ab42518dd30a1a400c5588bb3116e11fc1f74037803e16b401b801f005e08d45564037803e16b400f802f155a0cf40cc8443157a29fc55d835b015a2ac4019c33d0301007e00f8cbf00d6097c00f80c100d6026c6688f8901b203bc04a8033016e28c45198a1b143a288c27f872f01aa05b40fc8357113e229445387f50b1a1e8c3f78fd7046e09dc13a82b509ea219c15f8037014a068430486d10e4902de00f806b013633447c480ef0066025405b80bd832629e205bc0c10672152c06a8573032607e44368a7714de122427f8637114e37743f787a50cb613d434881ab0c1a0bd40d4838914d900ce19c873504f20bbc118803320d63f747c983932095025666880ef06da3bac19c87350332425c04381b705de02f2035c01f0ade02dc06d8fe919a203bc1b68eeb1f120d0439a802b2026021c15d806b00ce0254019817b1f3a0aac10e8e3d113502de060826e80831bdc52b401f805e010400f895914d6008c56980e315ae2b7c1308a83016e04740a440f795060d6c0cd8ada816f207c44f8ccb1bae04f200fc041005e007c05b835f01ee037c53d40f7816e007c2b582db143607040218a6f14e6152423f900301ee1f8a0e0c56b217229dc0148489030722dc41f85b6816f007c2b78a6b144a2b7c2b28183070e2b6c05b862f0a69060e2b58a2500862b4c1d7854908fe14340a8c7e32005007e0c18a6b144a2b7456f854b0ad60d6c0a881c30a1a400c45b883f003e15dc09c847f1ea2158c569415181b605420decdd3150506de1af83391e26062c77580ef010e3e840db8e891fe5069e31b853483070ce40c181a70086036c0c08a6314f20cd453883a11dc229a20d3c35f0386069c73781bd03820d6c5158a33145202b42108a1d04ca046a0e0cbb306be15ac80188b3116e38cc41f857708fe2bbc7fc8e58837b0d7c21241a783860d6c2b58607116638cc0c581551cb229c20c1c3390ade29ec51a8b170596060c0e081998302010a0c1cb030a96060c57c847f0841060e58186d31ba6158c5498f51215a04e46c841818ac637fc0d1818080a7150420a4041808200bc029811d816615ac1a2895901d6047403f804315ae1bcc80188b31c6607f40aa84e115a904762b583450ade2b6c3c88029116e2b5441f8a4908fa06f45694053808200bc029811c827b072455f411d81660d6c2b5804312b22b745698ad7015a0cdc4d98a8304c62b6a029c041005e02cc1ad856b12b22b7424b80530cb61d944588dd9062102ce4ac8ade808305bc020804303263fa45168a3506be15a40c58155200622cc7198e59145501060b7804103263fa451a8a3106be00a40c688b501b21fe400e825f0ae501060b7804103263fa45198a3506be0cdc0c581550166070c0868a2a81673b8451583a11445010607e80408113141c58140518cb60e62017c051005e2a52029c0eb1f3101460298cbf00a200bc02981950306010c5588ab5157a2ae42a4850d0de60222028c1a7016500d64cd803500a204f427240ff8eea03fa059c02f00a60dbc0ca818300862ac455e8a67156a06648018abb117202cc24787a9048e07a453f40ff81ae3db42fb836d095a08bc1e5864901fe04720dfc4ad01d6414a0d3ccbf00a5066e2b5865f0c720c2a0ccc56b065626cc55c8ccb1556099c0e4823d14fd060e05f8a66805f014c017818300862a8454f8199197e2aa20ccc5690de606641b5418380460654532412d953e141c550402f805e014a07bc50d14e500be65f802e817b0db47758f890b2e02f466883431f8e04b442b402f830609b407b80431cde00bc24781af166606542eb8a7714de022632f847d08ed00be2b7818306de09b43c880f70086147c73781a7032a066c01780890e1636f46e0865f0de6133207bc18304da03da0dec0e90f2d06664598e33105607f20c1c26d04c20dbc2b7878d0306010c32a819519961c2c28f8e6f1b7637040cc8af9152618ec58b4199808617640cc81488307008c0ca8a7914f6060c53141af832a29ea0d3c19501ee010c57c8a9314f62c5458583270c7238ac58180a10a0e0bb207bc36f0ade03da0cdc56b14de298c53b847d045101fe2b0807f0ffd06660cc8043199607f40aa819b0cb6197c2028b0715ea005c565419b808607e41938353077a22c445988b51172376471987f90f52207c11c8ea515862bc40cd8aee8333010c0ca8a6f103e227c6eb87d7199617720c1c1f9064e065405f80eb092e3e64665865b14d215f444f84ff04da29da0a4ca7901c62c045848ccb03fa2b342ed81550331014e0cb8a1f00a605220a2c7330709014e0cb818306a60dbc77a8053028a036c06583af145215a4515811b149221846eb8607005628d20a2c05306de09ba029c36f00a60e1c02183af146a15a41b588b31c66378477d8a2b028a02040aa8e58834b122423f8af4808315841a28fd320aa1ffc207807f00823c820c1cef5032e15bc0c180db1ba607045198a2b1452108401e811b018228d20c1c36f0ade) (ReplayFast.packedGroup 6 0x15ac2a58b2f05261ee201dce4300760064019801f0662019403f808b06be06a439d8043038611fc0c5811715dd022e01381a90086030439d83ff038501fe1af81a900861cec0e183310316045c51540658352007c013804301821cec0e1854b146a069457c403b811a2a64052807f0b62374c23a803b0ad628940ea8105090a07e40708ad10cb6104c0328eca80ff2a6401d8019003e0cc403f8dd30115029600f8ad5007615ac00c8f9b0295022e00c8a2503aa069c56d407f8ad600645698a9913662b6a00cc07f014a0064045856f04d639e2045c0b715ba022c01980fb0332110c2b58af703b611fc7308150816f128c1c3804315a603ec221856b004e152423f80df06ca04b445b883f1db615da00cc0a500fe006405e8add1626022c0cc803301f6110c0ed8e6102390066052807f0032390c53b84890ad629940c1802880330b6c05280fb00fe3fa400c8adb004e15bc1e98534814b029405b8959143502de53580a5814a02dc0d48a32816f02940468a5c814b0b6c05240ad9462007450e40a58132289203fc0a5004e29ea035c06b00fd02ae24a8159076614b424a8563082614f482783b10a8602e425e80b680ff03f40e08f1d00fd025600f8a2515ba02ac0758ad700d60252052c02700760d7c06f8b1680772b7c013c17b197e009c01d8fe8804f00ac141803b0ade009c052854b066202b46e9808900860ebc1b68f8902aa1b94737851f0daa1d0444f885105761bac6638e031ad20bac56a40ad807632fc7f44027997e02942a5803b0ade075401381971b860bac45587a903d2287c0b286eb09a2054a013c03b03aa3fa405280270826370c452884b0ac61b541b68eeb00761cd42a181d3097202e40be813911262b52052c03b15ba065c66880eb146500ee721801f00761de41b0833f0506040c0068f6d011217dc6b58f8919a204c4167858b01b6394c262821b218100ee12f902d003e00ec0d48199088603447378569014a0cc436a8741115220fc2bb8033023502960d48199088615a4737801f16262a445538a3316020cb40fc84890342292409c88631bfe1fac2b18215031d00ee01d8a65032606ba01dc959003e06dc08c8181017603dc2b980a508b200ec0c9848914de033405684130cb6183453684912016070c2b48210807713fc44f81f90e5e286c0b6819d14463b840e1803b145504660c080bb0e5e40b45478a7703f205b40c98a31015e2c1c7708acb0232383a0dbc959094906be4ac8a1e835322b40444119833a227a07fc5f505bd03062b4856b161502d677081c280d715843999055082601ac05a40af811202fc0558181015e256455640af815606040ca8a66815732fc1418959006a135410440999c96022201ac03504ba007a046c0bf011100d64ac8089013200d4055828309aa15bc3c686e51cde147c057808d1b7d02be141856f0dca39bc28f86d51b7d026604c81bf011102660558219013209740ff40998132065456f835b20e902ae0448e4b015605cc0ff40ab8112392c055820f01fe15a40fc809902da065456f85d10b7d026653581e714f5023636c8b00811309a412c8cbf003e09b40d78043043a07640448af1199606a2044c0c1064a010c08c808d0aea15c40448e610f9e082c583408d808607f46658155015e02640db82070ad2023208cca9f15422a9455385070ad204620ecc1d90086084c6f0421d83b2010c1bf8213891603ac69a81fc83532be456981a9158506be72180431666084c13681ff197e06ba10cca79032a2b72105c0431cc20cc40c7850715fe26cc54f418f95de063c57b409981322c5a0d7c043041a15a41058c2d09ce06ba109c20d0ade0abc283819514e106de5838adb162a06dc565421187c629e2060c0c11531083e541819514c5083656b819514e508262b78ccb0411082e537819515a508263c882f7048e3bdc6ba41af835e2b7a103ca9315162a0c0db8a8083ff29940ca8a9881332a445668add064e0262057c04315422b5c5458b0903fe10cc56381f90c7602ba0f5c50b03d504662aa81188107154404142018aa21d620e4c3250391046e08d800283ff010c5784199867a06620f7c56d1cb1039e161906480d7039c03541db9766000a0ecc283003d05de19281768343151c2b481a110f900ee09f803a839b0bfc0e4c351216d070624a903c836f09cc1728ef8835741246e141a9864a02620d2c47f07c5068626c8bfc83371b640cd409985ca02620cdc2e7211900ee283803a831f141c0a54149829240fa0c0c28302f5033619a80cc82f7390c00f4165841e3db203ec07d161502260448b0a82930024154413d878a367a096c13d15bd001e3088615000d046e08d81a51451021e043817a823b15a424487e31ff5046623e818e81ef152c2a68a7881a3152c0b240c586721672060cad301ee2b7a05bc04b1ea502b63d084fe814b07e41f584fe81370d1429140958e66158406880c480d7125c6d8403784f22d42017c3451fa5007e017801f006e256454c4037803e2a5401b806b003e026c04a8043153a2a8450f8aa90a9210742868119152e0bbc0db8e948137287c5528489012a010c54e8aa1025a15a412f8a7d0b6614ac1608aa680d701ac4ac803680d7007c01b8a9500d6010c54e8a1f154211fc74a84a3153e10845534095806616ca035c339030216ca01bc01f005e)) (q (ReplayFast.packedGroup 6 0x2fc0014057817a256408b80eb1a92007408180e101fa0b941398749023900b602e80bc803b007404f802d00ba0db402b402d813e00b42de801c813f027c01680af006602cc06f8e431d2e0384072855902a6047405386d303ad02ce0578959017902be00e836d015e32fc05e40af81f6015a04fc01d06da40b41db805783761094001402d805a015c12f81ba80af32fc00ec01d0047005c13680e4803b008c1af8033017a3c4c7218ee101b2162407e809f1d2e03dc1ac873106720bd413581b900ae05b407281530cbe007419980a703f200a43fb87950a4e1f2c138900702e9015e1358a6300ae02da04fc25f0045015e5f0801c8047390c0c08023016602bc0a5813103763b8409b8147005a0544040806700ae03440c6841b013e0c9c0fc81e9063205e440985430afa13dc0f140b3804639e409b81470102015c00880028047008c1a181ba804702f473c817f0ac6000a00cc32f02da07e4053858d0f92061200bc95904c205240668019032a02ec060802301c6332c65f810b023204a400b80b2817705244ac819504c2033419a8e430176210444f8cbf199602cc1d48128829306540cc819d0292065c420889f1bae04047fd8cbf01ed052600c814901c10676721813a833306540cb86370032038c19589591c86038409d855906a60604387419784c2054a0cac05d01bd063e0b983c319e505ce089813d07b20f04674413d87ba0f6c09e411382263cf41ef83c91b31055e0ab8435048a0a620abc43502ae0f441dc8ce882af337c1e28d7a829f1ed41cd8f5b0b5103c607886068293008c0014097897e053a030c34300c2022c66880971f11028e22f8445053e11747c84051997e2bb466580db00a205241a980a3158105264ac8ad080a325640b9814902ae32fc1fe8ee116ae000c5548a970ab612ac3dd85a50a0a2a6c30682e90dea1ca444a8dd700a21d820abccbf0d06055c39d84a101d607f4001855b0f760e6437480990bf242ca0abc18f09aa05cc2508157154d063e0b986830962000c55384130f7603a4075846d07ca3fda0abc55d0a4216020a4c173153104363698551217503c60ab81ee800f095c0038269029600cc74b4007815a095c0038aa681a7104c24981cb01e211ba003c00704be095c53e40378926156c2698ec0800f001c0c786370e7609a412f826b04ae00cc16b865501a634541688a43014e2c7a003c26904ae287c00380028063164482d400786f21dfc1bd8377066a063c12b80370e7609a42ad84b30386104c3db849306f21dfc1bd837704be09ac12b8149063a1cdc39c8009000e06540e283e50896393c3f3818b0552068c0aa8031169204345a641958012388c78a830f0fda3ac40fa41498ab612cc20985430292388c6988f85098239fc09a83208293104c3db84930ab607141f2844b09961f1c0c54037866a18dc0ca8b5d16c6093444288871bae1fac6ec87430e7e15ec29386cd169206b401b8148832b18dc7ba88a70f4a093454d41938ab61fb20c7c25704d62a92019c033000500a609d80f70052054a0c1cdd3037506060b28ccb02ca045c171800305d6040c13c81bb0f3201ea0bdcae90f02036a0a0c59b0696087c71540198032050202ec01900b9000e00c800282ef006446b409d803202720b7c0191ddd059600c900c82b300645c4415380322a320a8c01914a1052e00c8a448277006455141318032296a094c01916f1048600c8ba4823b006457e411b80322ea208cc0191739045e00c8ad8821700645cc410580322e42081c019156d040600c8b0481fb006456440f780322c42072c0191619038600c8a7481bf006458740db80322b9a068c019147d033600c8b428183006459640bd803228ba05dc01916b502de00c8b34816b00645d540b380322e8a057c01914c102b6101907702163c4a055c519067501e677e85210826157c084800b03123c747a080791a6a05fa052c1d31d860c344228066813312640ee409588a23e22046c4650229022e2af8f5081130c940e6407f80320e02032c63701ca37240bb40638a163ad40414043a0221d02020c019027500ee2b681ea806b1bcc020402983f20382013c7811841007e4db80198032007c044802706aa00a44098dd700a20ef2014c019032a00d40148a730302299c77081c914d100d6046801e804f00a400f8089003206540138a7b16160264011899b1dc22c5c55e813916062b3c2178200805302bc00fc019032e0dbc7f4801f0886010c7708181144628841728029143e018c0638efb1bde28cc09c8201145500a600c819706de3fa400f8443008606045108ee114460b9406d812903aa009c51a81f903d2204c1d4857d1462196c055401f9c8600640cb801f004e079c51a4019803205cc01a4019803e00d401d806512b200a400c816f041a3b840fd8abe80cb02bc01a403b806a009c05940359c8600640c98a1f02de007c013859f005206ac0fd852f024100a600c802902e600d400c8959005100d600c80290112064c04a40299c8605bc7f4826b0326287c013816f0b3e28c401488b50ff222c426c801f1fd20d7c01a8f83015900d60c980db145a0a2c5154019803200ec01a8e4312b2007c0138a7b14ca1cec0fd81ab016a29a201ac03b0202006401d8fe903022c8c0138b3100ca00d45958ee103f62c92032c0190076060459180271662) (ReplayFast.packedGroup 6 0x3a4453b8021160e02ac04a40218006374c54780e503ce008455c82e908922b2a031c0e5011a2b2c7708062811b039401980ad16263c4c53b80030ab60d6437a808f0156000457f8233113e375c3b0865b0926160404681c4811f0394031c0ad1626018c583407d84d2039400181070eb601ae3c587331c8603ac03e818880c72bfc019810f14ed016e249855b0dd2034c1f287ec8087016c56f806b162e0cac0278365008628d4001819103163b847758a7b02ba2c2c05c8def0272018c581404f959e013c00180f7011e025453d408f80b62b7c0218512809f016c56f8043146a0d4407b800301760ba40478027009d023e02d8adf162e0cac1ba88151bb2023a05dc05b000603dc2ad809900d703dc001805b15be010c51a873300d5023e7b38b0280fb124c7cc86a70f6e34c43e3406b8322026c53d4043808603ac02d8adf031a0d941748ace8087016c56f826115260c9c07b8003020e390c5548ea501d6332c56788170f4620543f5826d162a12ac3c5806b0102023c2578b031616066c8468abd0d9a010c13e812480d7016c07b8003020e09b43c58adf04c22a4c1938e4315523a9440b87a30956156c2c085050e561b3458186d9157a01ac021405b80b601f205ac1f9085101f678980f901ee41dc03e815d00060b7458a8aa9006629ec0568b170ab23c4c03387b70a4203dc00184930ab60e5c5818e8b0da6028406481d7152501f602d80f700060d7c2098eeb20ee00cc53d855b02d6163c09583130012124c2c2807d0e163044581837b027e09ec55e405b800603dc20990770ab602ac00085a0802b067c2f3805b0c3a1f7c1d280151d9102ce249800280fb3bdc03e40af8eee3d52031c063051100361ea800c814b121c00640a387a2003204fc3db001902761e4800c812f0f14006409187820032044c3bf001902161dd800c81070ee400640818c1a0032025c50b00950086193881a8037006c0104079892601e2035ce4301d1017e19c806a80bb0d54078405b80be027a02cc3ed0145010e02190a880ab0f340064051813a02f2025c0cf01061b4c2a882f910961472022c08d0769001e02e8006808702bc2ae8006806b00d45164041881a02cc006400f8812055c00640078e7602f4003802d0d06003c009c0411cf1003e399835f0006006420985610b1d001e13c83450e66003c11580ed0026058c09380070375004e399800f039e0d147bf80bd05de39e42b28de100823d7c102400f86ca09e405e8733001e0bbc73c8de105460502007c733068a3dfc0fb8365017a3b840218013001e3bec0dd8e97008a031404080f709be03942b68de701b229340c3404386ca0634042818a801b02940068055020a010c5cb804b0ef62e4c028805880970154006810500862e5c66880d710de0154006810500960b5c5c5404b801a01540218b971eda3e2427980d70cb6041466880d900962e5402d85851c8202447b58b5914b2118c5c9405b80aa00340218b9703623342025c055001a04140218455172d010e0068043014a0162021c00d00aa2e340528a6d001a015408280fb0112016c5ca8559066e012c5c78ccb15821b4c021404b99962b041ac80fb0eb601540068105014a29b404484b500b62e540258b8d0466227c6eb87610cb607f407586310d7a13c400e400d81b6256405680a514da000c57582dd15d2003444f884104be2a12006c0ad001a070c6eb80650efe390c576900315350036052800d06be062c00187b7000213b4353407386ba0cf442281e50ac6124c20986a7209e3b0c04b838b05de01ca052c03300aa041404a800280f719341a4807b0a350256000809a80cb0b5c001405581b6015404a842700c9025602a836f014a016401580db00c211045574065814a015466880db06de016404a80611bea00ac5748aaf15d62a14032857a814b32fc02ac0b501b60dbc02c800315da01443dd810702f6029402a40b595da036c05a87330006026e249809a816b02945608ee1016a148405bc7b7000502d605a811b007a0482052c0db0dea0ba4575800315c61edc282810c81373bf42af809b0826029403c409b8826124c200807881132e4c0288a5880ab01545604087887a42ba03dc7ed0192053a010c021068601ec852808681030cfc81c400b800606ec03d82170036125420980810032002c338846c805b039401680fb01be000c85c81170112026c0c1816501ee054c193881b00320402044c0032172045c08180fd0c9202dc070859b0d9a410404440b7800642e40c88116805b00b406f40b3822605cc09e818f19cd02c62ca84c8815f157402e409f8bce186a035c2f5054d015e24c8000809737345cb401d80320714001401980060034019801d003208843998f0b02de0b8200cc00d0066007404f82f70ac6060402b80fb0a4a039c62c8883097a006407a87bd00fe032c1374019882605dc00c8495009601aa04fc413001a00cc02b801d1a92059c29280e70a0205dc24a80190c9201ae0b88ff680331e340b78646801b3b84006806b013e1cbc02b8e430276047407e827306ae038400c806d84be054a025c64500da012a035c01d02050036070805701f600740b681bb01be390c7708f1306be0cfc3998003020604ec07e80d90ac201ac006832f02b209cc44180e501ee14fc32f873103ee02c204fce7900af00b406f80bd00ae))) (q (q (ReplayFast.packedGroup 6 0x18a008c01b002200ea00dc07f00050046770801b00222afc04980028037006c77080408037007400d801102bd007600580028037008c0088a231dc20074021802304d62894011806d1dc20d940c581550386017401b4011804e004402680130062000a008c02b00360ba4159806d000601fc02d8505009e1bd4008819114e2043453c40118006004404a4041800601fc01dc0110a4100ae011801b05d20acc0368003146601fc02d8505009e1bd40868a2a803b009c02c401b80460acc036803b0006013c008807f0dea0004282801d0386006c096856d116638cc26e84b9011d00760368add00062b5400e88b11bb208cc7ba81bd14d5007601d801100020acc02786f506b2000c03f80310ec2196c015801c8077009c02a8075007614a40444037804628aa016c08d1e820f94022402b89e200da00dc01b00560e8c01386e900d2389c023802c80370e8c02080150746009c04185210035020e3b580418746009c290804080b301d402a80888037101c00d4049825e3b3476a804900b100ae290802a8023000c008807e80eb022c0418057211e418c03a80970936098c02d80610cad025e30b80550d69020e24d809c80eb02c40458f9c802b01ac00a8076805b00b40f68058808b00c401e87ec801b17cc006403783120ec403a8044803700dc00d8037012e33740418ce6813f1bcc0214097806e025c0518d78813b015401d401f8062384a005c01f00150046008800a80cb0194005409b815e002a039c0730015025604a800a813302ac005409385ba002a048cd390015023e353800a811b034c005408b86ce002a044c25b0015021604c800a80ff050c005407d895e002a03cc567001501de0e2800a80df1694005406d901a002a035c2d70015018e06e800a80c33844005405b996e002a02cce4f0015015e28c800a80ab1dec00540518eee002a026c7870015012e3c2800a807f1dfc005403d8926002a01dc587001500e62bf800a8063156c005402f8f6e002a016c00b0ab63a3408881ca8057002c3dd8002804f127c005401780ae002a009c5850015003600686188017002c01180bc8017005c00980fb0015004e00b8012803f156c04a84b300f10066006801901fe186200dc09f0122015466c4019801a388200bc019000d00460118003196e146400383af002e000c0138781005e004200bc043002e001c1d786f30ada006c56e804b0272007c44f8dd710a21d8c0f7834f1ff1007e1d38233155a022c535401b800e0ebc001803d1466064403c8a78802f001c0018ad51456064403c8a708023000c65b8505101a010c26a800700222b545808ab314e20d5483a401189aa001c25d801700222ab456e84eb0071004601e8010802f13540038a79007a29aa008c03b1575002e0058103002e06ec00180110ac6104c24a81d1018e04241c6817c802f1a0c01681171c8604ec08e906101f9002e00b802b0015005e0018dd30022006c147800a802b024c006c0170c26003400a80310942007a00ac017002a02cc0c040318166014200ac615002e00340f885cb0b9217142e385af1ae634dc6ad8d6d007e07cc0f08cd71a9e02246ae845f08ba347400a8d70802f17142e48031002e00340f886131aca007c0c0400d801a02cc2e2800d0b9200c2006c05b0c2a005c2e48061001a07cc2348036801b018c05e85c70c26185425b800d02b6097c03f400d80b6184c03180bd0c2a12dc035856100fe0d8403085c90b8e164c2c881f304ae0de402c801919a200342308f9302de01343b9406b8c26018c30a84b7017a018402d81f10b9617242e285c700d61e4c08f8e7880d70d84209845300d60124000812280d71de4156816f03e611a400640638c262564061405b80c602cc2e4805b00c717142e386130f121e4419f85a900050036031800d19c20214675400d813a00346be40639b1e36840448cf680c318542924037806e360c66d809d1aed00de01b800d0112365a01bcce5010a33ba00bc0170c26008200bc615014a00dc00b405b8b8a00c201bc5c50b9211d4018c1930005008e0018cbf04da008c134806b020d00ae66581ba805300a41b6802b004240b422b908f0302045c00c86eb0202108c08e402b80061a0c0158007006201fc00bc017017900c600186830056104c1b687350ab61a9c05b8cd11c160184033402b8032156c20987350b423e22014c7350006037c2ad8cbf1466124c04d8cd314f2064456e4007800e0d7c0c582650051001e4ac802b02a600cc015811d017a040407080a700ee040c00380df06be062c0aa802901e640b4021402b80060b5c3c39077005300840158017000600ac0808413004200c43998561036603dc2b6835f1c8604ec0c68eeb1c16197c06c80ef000a051401440318056037c05e80210066390c070813b00da029c05a402b9c86097c001855b0926334c02182d707ce16040198155004211ac4ac856d1e2600dc31784cb00de00c438381c520fa00ac1f28e4f0142016c53c8a9101522a9a02dc56d01aa016c53280f3153d016e503865f0bb232f2015c4930ab6160402d86a7026600ac03340618a4200ae2ad83970982393c12585950b463ce2010c00301ca008402184830042010c0158a771d2232fc518402b95b60084072804300c22ae4175802b1626390c5528aff06a61e7a010c07d14620394001806315b6) (ReplayFast.packedGroup 4 0x740028067028a002200cc0510051005e00380010036027c007400d800e007c00b40058132000a000c007000600047218009013600a2000c007001a006400080811b5a0014001803100f201ec004400d801a000a003c0070056000a00ac049011d00360068014803f1cd4399800480230044016400d8022003200cc011004100060528000801f008c1d740098022008c137400580221e2a000c003005e008c5158023002200f4209800506de00c400480010a423dcc08a8ec300ee3e24032878b00f60922004c0230016015c516803d000a00240aa805d0086018401440098046286c194836f1f1208fc0218503103500160118009144a001c0088023146200bc02b8001010201940258039000a01cc008805705e600641798057003e0ce413c8025072a021c27781df001d007e0118509004d001601c805702c205a427884f309da0e2c00f80050046012c12f80330a120054013403380220bcc1ae833904f2071c835808700a61f9c04840278046292c372814d1a51002600480270066010a015c02b20ed00ce01f806a80570264000803108263dcc0174009804e008c83b8f1300e200cc1af875b0062104c01e802f00560c74004800100de1c2c01a8e5f1822017c284402b9ee6163a013c0231449007600880848037004403e4017802e)) (q (ReplayFast.packedGroup 1 0x7402180170ada00447058135069e0024326815b008a1b342188cfb036a0b8c14a4009800e390c0044011800e00c401e8013003200bc0008e430022) (ReplayFast.packedGroup 0 0xc0038031001600f42098001000a003c006802f0026023c00a85050032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29314 : (runProg 6 (evenMask 217) (s29314,get4 s29314 0) p29314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h76 h79 h80 h84 h88 h103 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s29314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z4690,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,Z6148,Z1862,Z1862⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z163 u12 12),Z3823,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1304,(R (R Z4954 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2046,Z6573,Z2046,Z2046⟩,Z2835⟩,⟨⟨(R u16 Z358 16),(R (R Z4074 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u29 Z1473 29),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2240 u111 111),Z6951,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3042⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4356,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7740 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1133 88),(R (R Z4738 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1930,Z6288,Z1930,Z1930⟩,Z2705⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1347,(R (R Z4973 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u103 Z2065 103),Z6644,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u88 Z2875 88)⟩,⟨⟨(R u88 Z395 88),(R (R Z4102 u12 12) u76 76),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5109,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z7166 u64 64),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4491,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u106 106),Z5745,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2514 113),Z7779,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1177 88),Z4813,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1963,Z6416,Z1963,Z1963⟩,Z2764⟩,⟨⟨Z288,Z3979,Z288,Z288⟩,⟨Z1378,(R (R Z4992 u12 12) u76 76),Z1378,Z1378⟩,⟨(R Z2133 u106 106),(R Z6700 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z480 u12 12),Z4136,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1531 93),Z5449,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z7541,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z934,Z4550,Z934,Z934⟩,⟨Z1823,Z5938,Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R Z7832 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z4897,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u103 Z2013 103),Z6524,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2802⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4036,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1411,(R (R Z5012 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2212,Z6845,Z2212,Z2212⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z554,Z4182,Z554,Z554⟩,⟨(R u93 Z1583 93),Z5550,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2363 109),Z7708,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4606,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1839,(R Z6025 u64 64),Z1839,Z1839⟩,(R u49 Z2579 49),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,Z4704,Z1095,Z1095⟩,⟨Z1867,Z6192,Z1867,Z1867⟩,(R u60 Z2639 60)⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3828,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1315,(R (R (R Z4959 u12 12) u76 76) u106 106),Z1315,Z1315⟩,⟨Z2050,Z6588,Z2050,Z2050⟩,Z2852⟩,⟨⟨Z366,(R (R Z4080 u12 12) u76 76),Z366,Z366⟩,⟨(R u29 Z1480 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2244,Z7001,Z2244,Z2244⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4366,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5701,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z7746,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R (R Z4742 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1945,Z6364,Z1945,Z1945⟩,(R u113 Z2719 113)⟩,⟨⟨Z262,Z3878,Z262,Z262⟩,⟨Z1355,(R (R Z4978 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2070,Z6660,Z2070,Z2070⟩,(R u88 Z2881 88)⟩,⟨⟨(R u1 Z408 1),(R (R Z4107 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),Z5139,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z7280,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4518,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z5774,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z7798,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1184 88),Z4827,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1969,Z6432,Z1969,Z1969⟩,Z2774⟩,⟨⟨Z292,Z4006,Z292,Z292⟩,⟨Z1389,(R (R Z4997 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2156,(R Z6712 u64 64),Z2156,Z2156⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z506 u76 76),Z4148,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1535 93),(R Z5514 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),(R Z7545 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3196⟩,⟨⟨(R Z957 u20 20),Z4567,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1827,Z5976,Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z7846,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z4909 u12 12) u76 76),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R u103 Z2022 103),Z6536,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2813 u39 39)⟩,⟨⟨(R u79 Z334 79),Z4047,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u60 Z1420 60),(R (R Z5017 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2217,Z6850,Z2217,Z2217⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z558,Z4187,Z558,Z558⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5579,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2383 45),Z7715,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3246⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4615,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1848,Z6068,Z1848,Z1848⟩,(R u49 Z2589 49),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1117 u24 24),Z4715,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,Z6228,Z1871,Z1871⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z189 u76 76),Z3833,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1323,(R (R Z4964 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u103 Z2057 103),Z6604,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z380,(R (R Z4087 u12 12) u76 76),Z380,Z380⟩,⟨(R u93 Z1486 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2253,Z7028,Z2253,Z2253⟩,Z3051⟩,⟨⟨(R u16 Z791 16),Z4384,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1723,Z5712,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z7752,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1165,(R (R Z4747 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1949,Z6380,Z1949,Z1949⟩,Z2737⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨Z1359,(R (R Z4982 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2074,Z6680,Z2074,Z2074⟩,(R u88 Z2885 88)⟩,⟨⟨(R u65 Z446 65),(R (R Z4116 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1507 29),Z5147,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2303 45),Z7390,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z907 u20 20),Z4531,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1808 103),Z5788,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2523 49),Z7810,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1229 88),Z4844,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1974,(R Z6448 u64 64),Z1974,Z1974⟩,Z2782⟩,⟨⟨Z296,Z4011,Z296,Z296⟩,⟨Z1401,(R (R Z5002 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2160,Z6798,Z2160,Z2160⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z510 u106 106),Z4155,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1554 29),(R Z5525 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),Z7597,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3205⟩,⟨⟨(R u84 Z967 84),Z4582,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1831,Z5996,Z1831,Z1831⟩,(R u113 Z2555 113),Z3470⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R (R Z4914 u12 12) u76 76) u106 106),Z1254,Z1254⟩,⟨(R (R u103 Z2028 103) u111 111),Z6544,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u103 Z342 103),(R (R Z4052 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u84 Z1441 84),(R (R Z5023 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2224,Z6857,Z2224,Z2224⟩,(R u60 Z3003 60)⟩,⟨⟨(R u16 Z682 16),Z4326,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u16 Z1612 16),Z5621,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u16 Z2442 16),(R Z7729 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z4655 u106 106),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1852,Z6092,Z1852,Z1852⟩,(R u113 Z2603 113),Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1124 88),Z4731,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6260,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2675 u124 124)⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1336,(R (R Z4968 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u103 Z2061 103),(R Z6628 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2871⟩,⟨⟨Z386,(R (R (R Z4096 u12 12) u76 76) u106 106),Z386,Z386⟩,⟨(R u93 Z1492 93),Z5088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,(R Z7036 u64 64),Z2273,Z2273⟩,(R u60 Z3061 60)⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4431,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R Z1759 u106 106),Z5720,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2510 113),Z7770,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1170 u24 24),Z4799,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,Z6396,Z1956,Z1956⟩,Z2750⟩,⟨⟨Z282,Z3886,Z282,Z282⟩,⟨Z1369,(R (R Z4987 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2083,(R Z6688 u64 64),Z2083,Z2083⟩,(R u49 Z2895 49)⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z7523,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z923 84),Z4538,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1819,Z5859,Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z7825,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z4849,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨(R u103 Z2006 103),Z6508,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2786⟩,⟨⟨Z300,(R Z4022 u106 106),Z300,Z300⟩,⟨Z1407,(R (R Z5007 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2198,Z6839,Z2198,Z2198⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4170,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1566 29),Z5532,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),Z7689,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3209⟩,⟨⟨Z988,Z4588,Z988,Z988⟩,⟨Z1835,Z6012,Z1835,Z1835⟩,Z2574,Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z6564,Z2042,Z2042⟩,(R u103 Z2827 103)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4067 u12 12) u76 76),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u29 Z1468 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,(R Z6868 u64 64),Z2235,Z2235⟩,Z3012⟩,⟨⟨Z715,Z4336,Z715,Z715⟩,⟨(R u88 Z1647 88),Z5658,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2472,Z7734,Z2472,Z2472⟩,Z3294⟩,⟨⟨(R u29 Z1044 29),(R Z4671 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,Z6128,Z1857,Z1857⟩,(R u113 Z2613 113),Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R Z6168 u64 64),Z1864,Z1864⟩,Z2626⟩,⟨⟨(R Z164 u20 20),Z3825,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1307,(R (R Z4955 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2047,Z6576,Z2047,Z2047⟩,Z2840⟩,⟨⟨Z360,(R (R Z4075 u12 12) u76 76),Z360,Z360⟩,⟨(R u29 Z1474 29),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2241 u111 111),Z6984,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3043⟩,⟨⟨(R Z722 u77 77),Z4362,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5694,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7741,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1134 88),(R (R Z4739 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1936,(R Z6292 u64 64),Z1936,Z1936⟩,(R u113 Z2708 113)⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨Z1349,(R (R Z4974 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u103 Z2066 103),Z6648,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u88 Z2876 88)⟩,⟨⟨(R u88 Z398 88),(R (R Z4103 u12 12) u76 76),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨(R (R Z2293 u76 76) u124 124),Z7207,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4507,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R Z7781 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1180 88),Z4817,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1966,Z6420,Z1966,Z1966⟩,Z2771⟩,⟨⟨Z289,Z3980,Z289,Z289⟩,⟨Z1380,(R (R Z4993 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2145,Z6704,Z2145,Z2145⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z485 u12 12),Z4143,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1532 93),Z5459,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7542,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨Z936,Z4555,Z936,Z936⟩,⟨Z1824,Z5956,Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z7835,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z4906 u12 12) u76 76),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u103 Z2015 103),Z6528,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2808 u39 39)⟩,⟨⟨(R u79 Z328 79),Z4042,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1413,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1413,Z1413⟩,⟨Z2213,(R Z6847 u64 64),Z2213,Z2213⟩,(R Z2994 u124 124)⟩,⟨⟨(R u79 Z555 79),Z4183,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1590 93),(R Z5571 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z7710,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z1023 84),Z4607,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1845,(R Z6028 u64 64),Z1845,Z1845⟩,(R u49 Z2586 49),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1101,Z4706,Z1101,Z1101⟩,⟨Z1868,Z6200,Z1868,Z1868⟩,(R u60 Z2642 60)⟩,⟨⟨(R u84 Z179 84),Z3829,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1316,(R (R Z4960 u12 12) u76 76),Z1316,Z1316⟩,⟨(R Z2051 u39 39),Z6592,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u16 Z368 16),(R (R Z4083 u12 12) u76 76),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u29 Z1483 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2245 60),Z7011,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R Z3048 u124 124)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4374,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5708,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),(R Z7747 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R (R (R Z4744 u12 12) u76 76) u106 106),Z1148,Z1148⟩,⟨Z1946,Z6368,Z1946,Z1946⟩,(R u113 Z2720 113)⟩,⟨⟨Z263,Z3879,Z263,Z263⟩,⟨Z1356,(R (R Z4979 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2071,Z6664,Z2071,Z2071⟩,(R u88 Z2882 88)⟩,⟨⟨(R u65 Z434 65),(R (R Z4108 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1504 29),Z5142,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),Z7285,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z883,Z4519,Z883,Z883⟩,⟨(R u103 Z1796 103),Z5781,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),Z7806,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,(R Z4831 u106 106),Z1190,Z1190⟩,⟨Z1971,Z6436,Z1971,Z1971⟩,Z2775⟩,⟨⟨Z293,Z4007,Z293,Z293⟩,⟨Z1390,(R (R Z4998 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2157,Z6720,Z2157,Z2157⟩,Z2942⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4151,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1536 93),Z5516,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z7559,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3198⟩,⟨⟨(R Z958 u20 20),Z4574,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R Z7847 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z4910 u12 12) u76 76),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6537,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2815⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4048,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u60 Z1426 60),(R (R Z5019 u12 12) u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2218,Z6853,Z2218,Z2218⟩,Z2999⟩,⟨⟨(R Z562 u76 76),Z4188,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1594 93),Z5580,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),Z7725,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4616,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1849,Z6076,Z1849,Z1849⟩,(R u49 Z2590 49),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1118 u24 24),Z4716,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6232 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u84 Z2667 84)⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1324,(R (R Z4965 u12 12) u76 76),Z1324,Z1324⟩,⟨(R u103 Z2058 103),Z6608,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2867⟩,⟨⟨(R u88 Z382 88),(R (R Z4088 u12 12) u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1488 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2254 60),Z7029,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u16 Z792 16),Z4407,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1735,Z5713,Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R Z7753 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1166,(R (R Z4749 u12 12) u76 76),Z1166,Z1166⟩,⟨Z1950,Z6384,Z1950,Z1950⟩,Z2743⟩,⟨⟨Z275,Z3883,Z275,Z275⟩,⟨Z1360,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1360,Z1360⟩,⟨Z2075,Z6681,Z2075,Z2075⟩,(R u88 Z2886 88)⟩,⟨⟨(R u65 Z447 65),(R (R Z4118 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1508 29),(R Z5158 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2305 45),Z7493,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z908,Z4534,Z908,Z908⟩,⟨(R u103 Z1809 103),(R Z5800 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2524 49),(R Z7811 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1230 88),Z4845,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1975,Z6496,Z1975,Z1975⟩,Z2783⟩,⟨⟨Z297,Z4012,Z297,Z297⟩,⟨Z1402,(R (R Z5003 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2162,Z6809,Z2162,Z2162⟩,(R u60 Z2958 60)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4163 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1555 29),Z5526,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),Z7607,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3206⟩,⟨⟨(R u84 Z970 84),Z4583,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1832,Z6000,Z1832,Z1832⟩,(R u113 Z2556 113),Z3471⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6548,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u79 Z343 79),(R (R Z4062 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u84 Z1444 84),(R (R Z5024 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2225,Z6863,Z2225,Z2225⟩,(R u60 Z3005 60)⟩,⟨⟨Z688,Z4327,Z688,Z688⟩,⟨(R u16 Z1618 16),Z5623,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u16 Z2444 16),(R Z7731 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z4659 u106 106),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1853,Z6096,Z1853,Z1853⟩,(R u113 Z2604 113),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1125 88),(R (R Z4733 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6268,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2681⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,(R (R Z4969 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u103 Z2062 103),Z6632,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2872⟩,⟨⟨(R u88 Z389 88),(R (R Z4098 u12 12) u76 76),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1493 93),Z5097,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7087,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),(R Z4444 u106 106),(R u16 (R (R Z799 u12 12) u15 15) 16),(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨(R Z1760 u106 106),Z5723,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2511 113),Z7771,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1171 u24 24),Z4800,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1957,(R Z6400 u64 64),Z1957,Z1957⟩,Z2754⟩,⟨⟨Z284,(R (R Z3974 u12 12) u76 76),Z284,Z284⟩,⟨Z1370,(R (R Z4989 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z6692,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u49 Z2908 49)⟩,⟨⟨Z465,Z4131,Z465,Z465⟩,⟨(R u93 Z1528 93),Z5434,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),Z7531,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3158⟩,⟨⟨(R u84 Z924 84),Z4539,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1820,Z5864,Z1820,Z1820⟩,⟨(R u49 Z2528 49),(R Z7826 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4854,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u103 Z2007 103),Z6512,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2787⟩,⟨⟨(R Z321 u15 15),(R Z4023 u106 106),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1408,(R (R Z5008 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2209,Z6840,Z2209,Z2209⟩,Z2965⟩,⟨⟨(R Z536 u12 12),Z4174,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1568 29),Z5537,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),(R Z7696 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3211⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z4595 u106 106),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1836,Z6016,Z1836,Z1836⟩,Z2575,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,(R Z6565 u64 64),Z2043,Z2043⟩,(R u103 Z2830 103)⟩,⟨⟨Z353,(R (R Z4068 u12 12) u76 76),Z353,Z353⟩,⟨(R u29 Z1469 29),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2236 u111 111),Z6876,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3018⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4347,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u88 Z1650 88),Z5666,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2473,Z7735,Z2473,Z2473⟩,Z3298⟩,⟨⟨(R u29 Z1051 29),Z4675,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1858,Z6132,Z1858,Z1858⟩,(R u113 Z2614 113),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),Z4695,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1865,Z6180,Z1865,Z1865⟩,Z2628⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3826,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1309,(R (R Z4956 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2048,Z6580,Z2048,Z2048⟩,Z2841⟩,⟨⟨(R u16 Z362 16),(R (R Z4078 u12 12) u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u29 Z1475 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2242,Z6987,Z2242,Z2242⟩,Z3044⟩,⟨⟨(R u79 Z767 79),Z4363,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5698,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7742,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1135 88),(R (R Z4740 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1937,Z6352,Z1937,Z1937⟩,(R u113 Z2713 113)⟩,⟨⟨Z255,Z3876,Z255,Z255⟩,⟨Z1353,(R (R Z4975 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2067,(R Z6652 u64 64),Z2067,Z2067⟩,Z2877⟩,⟨⟨(R Z401 u80 80),(R (R Z4104 u12 12) u76 76),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1501 29),Z5127,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7245,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4510,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u39 39),(R Z5769 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2516 113),Z7789,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1181 88),Z4821,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1967,Z6424,Z1967,Z1967⟩,Z2772⟩,⟨⟨Z290,Z3992,Z290,Z290⟩,⟨Z1382,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1382,Z1382⟩,⟨Z2150,(R Z6708 u64 64),Z2150,Z2150⟩,(R u113 Z2933 113)⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,⟨(R u93 Z1533 93),Z5472,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z7543,Z2329,Z2329⟩,Z3183⟩,⟨⟨Z953,Z4556,Z953,Z953⟩,⟨Z1825,Z5960,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z7844,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1242 88),(R (R Z4907 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2016 103),(R Z6532 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2809⟩,⟨⟨(R u79 Z331 79),Z4043,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1414,(R (R Z5015 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2214,Z6848,Z2214,Z2214⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R u79 Z556 79),Z4184,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5576,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2365 109),(R Z7711 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z1024 84),Z4608,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1846,Z6052,Z1846,Z1846⟩,(R u49 Z2587 49),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,Z4707,Z1112,Z1112⟩,⟨Z1869,Z6212,Z1869,Z1869⟩,(R u60 Z2645 60)⟩,⟨⟨(R u84 Z183 84),Z3830,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1321,(R (R Z4961 u12 12) u76 76),Z1321,Z1321⟩,⟨(R Z2053 u39 39),Z6596,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u16 Z371 16),(R (R Z4084 u12 12) u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1484 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2248 60),(R Z7015 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4378,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5710 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),Z7748,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨Z1160,(R (R Z4745 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1947,Z6372,Z1947,Z1947⟩,Z2731⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1357,(R (R Z4980 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2072,Z6668,Z2072,Z2072⟩,Z2883⟩,⟨⟨(R u65 Z440 65),(R (R Z4114 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1505 29),Z5143,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2301 45),Z7312,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3105⟩,⟨⟨(R Z904 u20 20),(R Z4526 u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1797 103),Z5784,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),(R Z7807 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z4836,Z1200,Z1200⟩,⟨Z1972,Z6440,Z1972,Z1972⟩,Z2780⟩,⟨⟨Z294,Z4008,Z294,Z294⟩,⟨Z1395,(R (R Z5000 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2158,Z6766,Z2158,Z2158⟩,Z2946⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4152,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1552,Z5520,Z1552,Z1552⟩,⟨(R u45 Z2333 45),(R Z7560 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3199⟩,⟨⟨(R Z959 u20 20),Z4575,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1829,Z5988,Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R Z7848 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z4911 u12 12) u76 76),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6540,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u79 Z340 79),(R (R Z4050 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5020 u12 12) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2219,(R Z6855 u64 64),Z2219,Z2219⟩,(R u60 Z3000 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4314,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5588,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2394 45),(R Z7726 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3259⟩,⟨⟨(R u84 Z1029 84),Z4619,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1850,Z6080,Z1850,Z1850⟩,(R u49 Z2591 49),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1119 u24 24),Z4719,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),Z6244,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z4966 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u103 Z2059 103),Z6620,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2868⟩,⟨⟨Z383,(R (R (R Z4094 u12 12) u76 76) u106 106),Z383,Z383⟩,⟨(R u93 Z1489 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2256 60),(R Z7030 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u16 Z793 16),Z4415,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1736,Z5715,Z1736,Z1736⟩,⟨(R u113 Z2508 113),Z7761,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R (R Z4750 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1951,Z6388,Z1951,Z1951⟩,Z2748⟩,⟨⟨Z277,Z3884,Z277,Z277⟩,⟨Z1362,(R (R Z4985 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2076,Z6683,Z2076,Z2076⟩,Z2887⟩,⟨⟨(R u65 Z452 65),(R (R Z4119 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1509 29),Z5183,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),Z7514,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u84 Z920 84),Z4535,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1815,(R Z5843 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z7818,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R u88 Z1231 88),Z4847,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1976,Z6500,Z1976,Z1976⟩,Z2784⟩,⟨⟨Z298,Z4015,Z298,Z298⟩,⟨Z1404,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1404,Z1404⟩,⟨Z2189,Z6831,Z2189,Z2189⟩,(R u60 Z2959 60)⟩,⟨⟨Z512,(R Z4164 u106 106),Z512,Z512⟩,⟨(R u29 Z1557 29),Z5527,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),Z7625,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3207⟩,⟨⟨(R u84 Z972 84),Z4584,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1833,Z6004,Z1833,Z1833⟩,(R u113 Z2557 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1266 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,Z6556,Z2030,Z2030⟩,Z2822⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4063 u12 12) u76 76),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u84 Z1450 84),(R (R Z5025 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2229,Z6864,Z2229,Z2229⟩,(R u60 Z3006 60)⟩,⟨⟨Z696,Z4332,Z696,Z696⟩,⟨(R (R Z1628 u24 24) u64 64),Z5648,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u16 Z2453 16),(R Z7732 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3292⟩,⟨⟨(R u84 Z1039 84),(R Z4667 u106 106),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1855,Z6116,Z1855,Z1855⟩,(R u113 Z2605 113),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,(R (R Z4736 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1924,Z6272,Z1924,Z1924⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R (R Z4970 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u103 Z2063 103),Z6636,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u88 Z2873 88)⟩,⟨⟨(R u88 Z391 88),(R (R Z4099 u12 12) u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1495 93),Z5104,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7127 u64 64),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4447,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨Z1761,Z5738,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z7775 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1172 u24 24),Z4801,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1961,Z6408,Z1961,Z1961⟩,Z2762⟩,⟨⟨Z286,(R (R Z3975 u12 12) u76 76),Z286,Z286⟩,⟨Z1374,(R (R Z4990 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u109 Z2121 109),Z6696,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2916⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,⟨(R u93 Z1529 93),Z5439,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z7539,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z925 84),Z4546,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1821,Z5868,Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R Z7829 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1237 88),Z4857,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u103 Z2009 103),Z6516,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2791⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4024 u106 106),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1409,(R (R Z5010 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2210,Z6841,Z2210,Z2210⟩,Z2979⟩,⟨⟨(R u79 Z550 79),Z4175,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1580 93),(R Z5544 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),(R Z7704 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3229⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4599,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1837,Z6020,Z1837,Z1837⟩,(R u49 Z2576 49),Z3498⟩⟩,⟨⟨⟨Z141,Z3801,Z141,Z141⟩,⟨(R u93 Z1287 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,(R Z6568 u64 64),Z2044,Z2044⟩,(R u103 Z2832 103)⟩,⟨⟨Z354,(R (R Z4070 u12 12) u76 76),Z354,Z354⟩,⟨(R u29 Z1470 29),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2237 u111 111),(R Z6877 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3037⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4351,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1655 u80 80),Z5670,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2475,Z7738,Z2475,Z2475⟩,Z3299⟩,⟨⟨(R u29 Z1057 29),Z4679,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1859,Z6136,Z1859,Z1859⟩,(R u113 Z2615 113),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1091,Z4696,Z1091,Z1091⟩,⟨Z1866,Z6184,Z1866,Z1866⟩,(R u60 Z2636 60)⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3827,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1311,(R (R Z4957 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2049,Z6584,Z2049,Z2049⟩,Z2846⟩,⟨⟨(R u16 Z364 16),(R (R Z4079 u12 12) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1477 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,(R Z6991 u64 64),Z2243,Z2243⟩,(R Z3046 u124 124)⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4364,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5700,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7743,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1137 88),(R (R Z4741 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1943,Z6360,Z1943,Z1943⟩,(R u113 Z2714 113)⟩,⟨⟨Z261,Z3877,Z261,Z261⟩,⟨Z1354,(R (R Z4977 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2068,Z6656,Z2068,Z2068⟩,(R u88 Z2879 88)⟩,⟨⟨Z406,(R (R Z4106 u12 12) u76 76),Z406,Z406⟩,⟨(R u29 Z1502 29),Z5133,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z7267,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4515,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),(R Z5772 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),Z7797,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1183 88),Z4822,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1968,Z6428,Z1968,Z1968⟩,Z2773⟩,⟨⟨Z291,Z4004,Z291,Z291⟩,⟨Z1383,(R (R Z4996 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2151,(R Z6709 u64 64),Z2151,Z2151⟩,(R u113 Z2934 113)⟩,⟨⟨Z502,Z4147,Z502,Z502⟩,⟨(R u93 Z1534 93),Z5501,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z7544,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3195⟩,⟨⟨Z954,(R Z4564 u106 106),Z954,Z954⟩,⟨Z1826,Z5968,Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R Z7845 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1243 88),(R (R Z4908 u12 12) u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u103 Z2019 103),Z6533,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u103 Z333 103),Z4044,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u60 Z1417 60),(R (R Z5016 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2215,Z6849,Z2215,Z2215⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u79 Z557 79),Z4186,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1592 93),Z5577,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2381 u106 106),Z7713,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3242⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4614,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1847,Z6060,Z1847,Z1847⟩,(R u49 Z2588 49),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨Z1870,Z6224,Z1870,Z1870⟩,(R Z2651 u20 20)⟩,⟨⟨(R u84 Z186 84),Z3831,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1322,(R (R Z4962 u12 12) u76 76),Z1322,Z1322⟩,⟨(R Z2055 u39 39),(R Z6600 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R Z376 u24 24),(R (R Z4086 u12 12) u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u93 Z1485 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2250 60),Z7017,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3050 u124 124)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4379,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z7751,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,(R (R Z4746 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1948,Z6376,Z1948,Z1948⟩,Z2734⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨Z1358,(R (R Z4981 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2073,(R Z6672 u64 64),Z2073,Z2073⟩,(R u88 Z2884 88)⟩,⟨⟨(R u65 Z441 65),(R (R Z4115 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1506 29),Z5144,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2302 45),Z7323,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z906 u20 20),(R Z4527 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1798 103),Z5785,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2522,Z7809,Z2522,Z2522⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4839,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1973,Z6444,Z1973,Z1973⟩,Z2781⟩,⟨⟨Z295,Z4010,Z295,Z295⟩,⟨Z1396,(R (R Z5001 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2159,Z6770,Z2159,Z2159⟩,(R u60 Z2950 60)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4154,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1553,Z5523,Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R Z7587 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3202⟩,⟨⟨(R Z960 u20 20),Z4576,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,Z5992,Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z7851 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1251 88),(R (R Z4912 u12 12) u76 76),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6541,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2818⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4051 u12 12) u76 76),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1440,(R (R (R Z5022 u12 12) u76 76) u106 106),Z1440,Z1440⟩,⟨Z2223,Z6856,Z2223,Z2223⟩,(R u60 Z3002 60)⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨Z2435,Z7728,Z2435,Z2435⟩,(R Z3260 u111 111)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z4651 u106 106),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1851,Z6084,Z1851,Z1851⟩,(R u113 Z2602 113),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1121 u24 24),Z4730,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1906 109),Z6252,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R (R Z4967 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u103 Z2060 103),Z6624,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u88 Z2870 88)⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1490 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2259 60),(R Z7035 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u16 Z797 16),Z4427,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1751,Z5716,Z1751,Z1751⟩,⟨(R u113 Z2509 113),Z7769,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1169 u24 24),Z4754,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1954,Z6392,Z1954,Z1954⟩,Z2749⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨Z1368,(R (R Z4986 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2082,Z6684,Z2082,Z2082⟩,Z2893⟩,⟨⟨(R Z455 u77 77),(R (R Z4120 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1510 29),Z5185,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),(R Z7521 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z922 84),Z4536,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z7824,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4848,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u103 Z2004 103),Z6504,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2785⟩,⟨⟨Z299,Z4016,Z299,Z299⟩,⟨Z1406,(R (R Z5006 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2197,(R Z6838 u64 64),Z2197,Z2197⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4167,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1564 29),Z5531,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R Z7626 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3208⟩,⟨⟨Z979,Z4587,Z979,Z979⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,(R u113 Z2558 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1267 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2041,Z6560,Z2041,Z2041⟩,(R u103 Z2823 103)⟩,⟨⟨(R u103 Z345 103),(R (R Z4066 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5027 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2230,Z6866,Z2230,Z2230⟩,(R u60 Z3009 60)⟩,⟨⟨Z714,Z4334,Z714,Z714⟩,⟨(R u88 Z1641 88),Z5653,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2456 u64 64),Z7733,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3293⟩,⟨⟨Z1042,(R Z4670 u106 106),Z1042,Z1042⟩,⟨Z1856,Z6120,Z1856,Z1856⟩,(R u113 Z2612 113),Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,(R (R Z4737 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1925,Z6284,Z1925,Z1925⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z244 u77 77),Z3873,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1345,(R (R (R Z4972 u12 12) u76 76) u106 106),Z1345,Z1345⟩,⟨(R u103 Z2064 103),Z6640,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2874⟩,⟨⟨Z392,(R (R Z4100 u12 12) u76 76),Z392,Z392⟩,⟨(R u93 Z1497 93),Z5106,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7165,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4474,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u106 106),Z5743,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2513 113),Z7776,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1173 u24 24),Z4808,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1962,Z6412,Z1962,Z1962⟩,Z2763⟩,⟨⟨Z287,(R (R Z3976 u12 12) u76 76),Z287,Z287⟩,⟨Z1375,(R (R Z4991 u12 12) u76 76),Z1375,Z1375⟩,⟨(R u109 Z2122 109),(R Z6697 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z478,Z4135,Z478,Z478⟩,⟨(R u93 Z1530 93),Z5441,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),Z7540,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z926,Z4547,Z926,Z926⟩,⟨Z1822,Z5874,Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R Z7831 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z4887 u106 106),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u103 Z2010 103),Z6520,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2796⟩,⟨⟨(R Z323 u39 39),Z4035,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1410,(R (R Z5011 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2211,Z6842,Z2211,Z2211⟩,Z2990⟩,⟨⟨(R u79 Z551 79),Z4176,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5547,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2359 109),Z7707,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4603,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1838,Z6024,Z1838,Z1838⟩,(R u49 Z2578 49),Z3500⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3818,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1293 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,Z6572,Z2045,Z2045⟩,(R u103 Z2833 103)⟩,⟨⟨(R u16 Z355 16),(R (R Z4071 u12 12) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 Z1471 29),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2238 u111 111),Z6914,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3038⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4354,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,Z7739,Z2478,Z2478⟩,Z3300⟩,⟨⟨(R u93 Z1070 93),Z4687,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,Z6144,Z1861,Z1861⟩,(R u113 Z2616 113),Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29314 ok29314)
