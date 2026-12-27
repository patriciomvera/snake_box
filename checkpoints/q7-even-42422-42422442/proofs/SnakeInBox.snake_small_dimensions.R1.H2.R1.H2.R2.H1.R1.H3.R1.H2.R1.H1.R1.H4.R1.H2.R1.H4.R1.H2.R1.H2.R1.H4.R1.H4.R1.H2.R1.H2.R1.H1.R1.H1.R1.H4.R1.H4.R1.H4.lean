import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s20489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597504) (lf 57349) (lf 57349)) (node (lf 135802505339063) (lf 900819985864507432) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 134148673929296) (lf 1728715) (lf 1728715)) (node (lf 3277089) (lf 9445804931310846591046) (lf 3277089) (lf 3277089))) (node (node (lf 46731190542357) (lf 9371657641756916432920) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592287) (lf 100059853537326) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1108015258624950284) (lf 1990885) (lf 1990885)) (lf 3211609)) (node (node (lf 14563877015) (lf 9298122867041077215256) (lf 14563877015) (lf 14563877015)) (node (lf 13758980235) (lf 13422362688) (lf 13758980235) (lf 13758980235)) (node (lf 15906726093) (lf 8560027923010472411158) (lf 15906726093) (lf 15906726093)) (lf 900803493190197272)) (node (node (lf 126456052375714) (lf 10469507100) (lf 126456052375714) (lf 126456052375714)) (node (lf 65426915254295) (lf 138001997414414) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792889672658288700) (lf 8707755006783841157158) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 109964249595944))) (node (node (node (lf 7158066364012550996100) (lf 1144026463994478659) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737953558569) (lf 963886874261880872) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369885) (lf 1130534364192292972) (lf 8389369885) (lf 8389369885)) (node (lf 3506479) (lf 9003056061838852423768) (lf 3506479) (lf 3506479))) (node (node (lf 117108525670533) (lf 963853888912719896) (lf 117108525670533) (lf 117108525670533)) (node (lf 614467) (lf 14362001454) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1153011673150554126) (lf 7047258181) (lf 7047258181)) (lf 3260771)) (node (node (lf 51129237020685) (lf 85764994301980) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436432399) (lf 1144037459110920256) (lf 5436432399) (lf 5436432399)) (node (lf 2105581) (lf 7969741127546529169444) (lf 2105581) (lf 2105581)) (lf 107212853018652)) (node (node (lf 34637770711055) (lf 123155772080156) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076770979996205891734) (lf 828752495148040219) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106334) (lf 9445615772429915291704) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 116561319460908))) (node (node (node (lf 4764917767) (lf 1135030264486920288) (lf 4764917767) (lf 4764917767)) (node (lf 516123) (lf 12080021548) (lf 516123) (lf 516123)) (node (lf 778327) (lf 972867685371379724) (lf 778327) (lf 778327)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 810731500105793560) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8412670170696942895236) (lf 7527172400960118521908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 127550328799246) (lf 7986815079) (lf 7986815079)) (lf 3187075)) (node (node (lf 6509813789) (lf 963856087935975452) (lf 6509813789) (lf 6509813789)) (node (lf 5839167571) (lf 9298167931624653324364) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 8707745998485074772004) (lf 134705544077493) (lf 134705544077493)) (lf 10940022812)) (node (node (lf 29140480991253) (lf 1008893184392413214) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438467608) (lf 1130537658029604902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3187075) (lf 9445624786226239815748) (lf 3187075) (lf 3187075)) (lf 1597486))) (node (node (node (lf 111062084173963) (lf 7379400274593406222360) (lf 111062084173963) (lf 111062084173963)) (node (lf 4362575917) (lf 13690830892) (lf 4362575917) (lf 4362575917)) (node (lf 8657838169) (lf 1044942872669356044) (lf 8657838169) (lf 8657838169)) (lf 3391821)) (node (node (lf 7895918115861830975622) (lf 10201071640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57730333745223) (lf 918834384642506806) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 7969732111551181389844) (lf 15503777959) (lf 15503777959)) (lf 734172511369134104)) (node (node (lf 1466531) (lf 7379508363183486566428) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 138553498501216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310192311) (lf 8781623046772594769956) (lf 140204310192311) (lf 140204310192311)) (lf 954849988058832926)) (node (node (lf 9002857885867424759956) (lf 112160789856286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627905540248) (lf 1153029267149291588) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326229) (lf 9445831951809099235396) (lf 3326229) (lf 3326229)) (lf 1008906383028650038)))) (node (node (node (node (lf 155659) (lf 918844288233209928) (lf 155659) (lf 155659)) (node (lf 100617327796375) (lf 112155286831144) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 1130531064315183192) (lf 1663131) (lf 1663131)) (node (lf 3260711) (lf 1098997064119550032) (lf 3260711) (lf 3260711))) (node (node (lf 83418980732527781374738436) (lf 83567179005976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243487) (lf 112155286831150) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 738672804676943886) (lf 1990887) (lf 1990887)) (lf 3359067)) (node (node (lf 119309428007061) (lf 9371954879332323426328) (lf 119309428007061) (lf 119309428007061)) (node (lf 59928820162629) (lf 13690830912) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484301) (lf 7969885235038023893014) (lf 16980484301) (lf 16980484301)) (lf 954870333587488792)) (node (node (lf 57727112241189) (lf 8265042150715703230492) (lf 57727112241189) (lf 57727112241189)) (node (lf 103367511432038939215151174) (lf 127553751547918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345131196) (lf 1071947978161913894) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1335336))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (node (lf 35737953542169) (lf 14362001448) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 1130538762775740532) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 9445840970003470270552) (lf 3391797) (lf 3391797))) (node (node (lf 7822230220957885309074) (lf 1143997876691894296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1663171) (lf 1144037459110920238) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1062940778772611086) (lf 6778560549) (lf 6778560549)) (lf 3260777)) (node (node (lf 990895282651873428) (lf 900805692213231644) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7449747471) (lf 8265060189303468556360) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 7305739405685070168100) (lf 16577896691) (lf 16577896691)) (lf 810737553593761820)) (node (node (lf 11142328850567594852366) (lf 139648446742556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348821) (lf 90165322481691) (lf 53332287348821) (lf 53332287348821)) (node (lf 9408965512754617893054) (lf 1153022668267192376) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 123158389325868))) (node (node (node (lf 1630343) (lf 16913031292) (lf 1630343) (lf 1630343)) (node (lf 1548467) (lf 12214255660) (lf 1548467) (lf 1548467)) (node (lf 778271) (lf 1153011673150554124) (lf 778271) (lf 778271)) (lf 3506497)) (node (node (lf 118207768879251) (lf 9371756720948718764056) (lf 118207768879251) (lf 118207768879251)) (node (lf 98531217821732469624815622) (lf 112162266251316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1044953867785797646) (lf 7986798663) (lf 7986798663)) (lf 3416479)) (node (node (lf 4362313753) (lf 1144000075715149852) (lf 4362313753) (lf 4362313753)) (node (lf 1744981) (lf 9372081008709192351820) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 8560181053094384680996) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 89620801191966)) (node (node (lf 64325255864341) (lf 8264952079822667284510) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441764505) (lf 1130534360702631992) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 1107993268392165444) (lf 3350935) (lf 3350935)) (lf 98960543318068))) (node (node (node (lf 2080497675) (lf 85772107743256) (lf 2080497675) (lf 2080497675)) (node (lf 4094074909) (lf 14227767340) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474265) (lf 1062958370958917644) (lf 141302345474265) (lf 141302345474265)) (lf 3457359)) (node (node (lf 1253401) (lf 8265042148516679974936) (lf 1253401) (lf 1253401)) (node (lf 57730333810761) (lf 1144014369366474806) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760168) (lf 8560117993903508357140) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 878288798956634136)) (node (node (lf 88255274414891845003001860) (lf 819740898383806492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311307415701) (lf 16844439564) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 8781713118765142343716) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1008893184392585246)) (node (node (lf 1499191) (lf 9298167906335885885470) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 1130531063107223622) (lf 761883) (lf 761883)) (node (lf 3326231) (lf 1098987168514834502) (lf 3326231) (lf 3326231)) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 954875284275494988) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651925158) (lf 138546787123240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 1153040262265569368) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 1153049056546455632) (lf 3375405) (lf 3375405))) (node (node (lf 117108525670547) (lf 963853888912687128) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325175) (lf 524334) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 891802890870751246) (lf 1925315) (lf 1925315)) (lf 3539291)) (node (node (lf 253979) (lf 711654505716105244) (lf 253979) (lf 253979)) (node (lf 100344827939109294114947140) (lf 14227767360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 1044917583902015510) (lf 8523735087) (lf 8523735087)) (lf 10201096216)) (node (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 135804250415303) (lf 138004682096654) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 8781713119864653971494) (lf 2089087) (lf 2089087)) (lf 98960543219756))) (node (node (node (lf 1613957) (lf 14362632278) (lf 1613957) (lf 1613957)) (node (lf 11511056563710617518104) (lf 16912449576) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16980353229) (lf 5368823820) (lf 16980353229) (lf 16980353229)) (node (lf 3506487) (lf 9445831971600308535400) (lf 3506487) (lf 3506487))) (node (node (lf 1237015) (lf 918817891967942680) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 100067638165556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1098986069003108366) (lf 16443613413) (lf 16443613413)) (lf 3285391)) (node (node (lf 4228112407) (lf 1008892084880736284) (lf 4228112407) (lf 4228112407)) (node (lf 12322920488879407054918) (lf 123158724870216) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68727329300565) (lf 8781478931584518651940) (lf 68727329300565) (lf 68727329300565)) (lf 900809546141335580)) (node (node (lf 12282405043) (lf 900806791724859422) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 1062939682415673380) (lf 53332287348761) (lf 53332287348761)) (node (lf 70927023611969) (lf 9445777902016500924472) (lf 70927023611969) (lf 70927023611969)) (lf 139648916504620))) (node (node (node (lf 1253511) (lf 1144052854756982908) (lf 1253511) (lf 1253511)) (node (lf 1564851) (lf 117653516058668) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1062940778772611084) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 118207768879239) (lf 8264961083723387158552) (lf 118207768879239) (lf 118207768879239)) (node (lf 8486466154191170060422) (lf 9371909858729212428340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1071986461069115406) (lf 16577798375) (lf 16577798375)) (lf 3539325)) (node (node (lf 1297071879068287000) (lf 954848888547033116) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 64327403610133) (lf 9371954912317672259668) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975260727) (lf 9445624768634053771300) (lf 69826975260727) (lf 69826975260727)) (lf 810734798842003486)) (node (node (lf 93091568025198314593222676) (lf 918821190502973470) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622493385) (lf 138001863278660) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178765) (lf 9002983993249698086980) (lf 3178765) (lf 3178765)) (lf 1008905283517022260))) (node (node (node (lf 1543675923) (lf 711652306961285144) (lf 1543675923) (lf 1543675923)) (node (lf 8389107741) (lf 1135030259721961516) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668572) (lf 130849266335756) (lf 140752589668572) (lf 140752589668572)) (lf 3391829)) (node (node (lf 5972893719) (lf 112160387203096) (lf 5972893719) (lf 5972893719)) (node (lf 14564270277) (lf 116560447045686) (lf 14564270277) (lf 14564270277)) (node (lf 7449976939) (lf 972858889278717972) (lf 7449976939) (lf 7449976939)) (lf 107212584615960)) (node (node (lf 1026919682161262724) (lf 8264961085922410414108) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8117540287063797563540) (lf 138004547862540) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040507) (lf 9445804912619148918820) (lf 1040507) (lf 1040507)) (lf 13087522846)) (node (node (lf 65424767508503) (lf 123151745122344) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 1130534361642156102) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 9002983994349209714758) (lf 3473693) (lf 3473693)) (lf 116553870237760)))) (node (node (node (node (lf 1335431) (lf 1008918479804039244) (lf 1335431) (lf 1335431)) (node (lf 1515577) (lf 1008916274136809512) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 1071984265065775208) (lf 8389369941) (lf 8389369941)) (node (lf 3506477) (lf 1153051255569743952) (lf 3506477) (lf 3506477))) (node (node (lf 117108525703317) (lf 819738698689380376) (lf 117108525703317) (lf 117108525703317)) (node (lf 11806492703664705601592) (lf 1008918473160097838) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 1062939679260966926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490145)) (node (node (lf 1269899) (lf 7379409283991684235292) (lf 1269899) (lf 1269899)) (node (lf 129756131049668) (lf 1135024762163740736) (lf 129756131049668) (lf 129756131049668)) (node (lf 1958125) (lf 9076897045045469675542) (lf 1958125) (lf 1958125)) (lf 1144003925751349272)) (node (node (lf 11068532865973856059428) (lf 116558702215196) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 135804116066455) (lf 1153006726691160084) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186097745982) (lf 9076897053841562697766) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 109964249595948))) (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (node (lf 101717040857240) (lf 123151745138732) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510338135) (lf 828752495148040204) (lf 6510338135) (lf 6510338135)) (node (lf 3440955) (lf 9445831974898843418734) (lf 3440955) (lf 3440955))) (node (node (lf 47830836371475) (lf 10200924184) (lf 47830836371475) (lf 47830836371475)) (node (lf 117111747289221) (lf 1008905279020466228) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1062958370958917646) (lf 16443547813) (lf 16443547813)) (lf 3252619)) (node (node (lf 999903581552459926) (lf 810733698323677212) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6510223437) (lf 116561923440716) (lf 6510223437) (lf 6510223437)) (node (lf 139104664576181) (lf 7305793448880598712356) (lf 139104664576181) (lf 139104664576181)) (lf 954848888547205148)) (node (node (lf 1482805) (lf 86865713922078) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 137999850012710) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067233) (lf 891820483728162884) (lf 17249067233) (lf 17249067233)) (lf 109962102112302))) (node (node (node (lf 1646745) (lf 702645107840745496) (lf 1646745) (lf 1646745)) (node (lf 2056371) (lf 139646432968748) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1062950674377408524) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 100615985488007) (lf 918817891968090136) (lf 100615985488007) (lf 100615985488007)) (node (lf 48933166964805) (lf 138550545711156) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 6125057704176870785044) (lf 16040911047) (lf 16040911047)) (lf 3441023)) (node (node (lf 417827) (lf 1134992876326207516) (lf 417827) (lf 417827)) (node (lf 102762089264516544363790356) (lf 123159664394326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310421719) (lf 1071946878650286116) (lf 140204310421719) (lf 140204310421719)) (lf 900809546275553310)) (node (node (lf 134702591025301) (lf 10603724830) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905638600) (lf 1130533261996294212) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3162383) (lf 9076843027138708570180) (lf 3162383) (lf 3162383)) (lf 1144013269854871604))) (node (node (node (lf 7748434236364146507923) (lf 7379409281792660979736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551150149788) (lf 1144052852273938476) (lf 138551150149788) (lf 138551150149788)) (node (lf 827427) (lf 1062977062656868364) (lf 827427) (lf 827427)) (lf 3408215)) (node (node (lf 5973155865) (lf 116558433779736) (lf 5973155865) (lf 5973155865)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 68726792429613) (lf 6789140491931134230550) (lf 68726792429613) (lf 68726792429613)) (lf 819744752580083736)) (node (node (lf 30239321546759) (lf 900805692213428252) (lf 30239321546759) (lf 30239321546759)) (node (lf 9003002018649834291348) (lf 90168208162830) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056427) (lf 9002839861568947552294) (lf 2056427) (lf 2056427)) (lf 98966985670696)) (node (node (lf 93696104703966975552176150) (lf 954862082686615592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 129752774836304) (lf 1827027) (lf 1827027)) (node (lf 3473695) (lf 9076843028238220197958) (lf 3473695) (lf 3473695)) (lf 123158389325888))))) (node (node (node (node (node (lf 155653) (lf 138549404860480) (lf 155653) (lf 155653)) (node (lf 101717107859607) (lf 1008906378532012072) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 138005084799056) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 9445831952908610863174) (lf 3195173) (lf 3195173))) (node (node (lf 46732801155093) (lf 83565971046424) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523358271) (lf 1008906378532012078) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1153051255569743884) (lf 1876163) (lf 1876163)) (lf 3277145)) (node (node (lf 119309428007063) (lf 9371909843336049639448) (lf 119309428007063) (lf 119309428007063)) (node (lf 15772246155) (lf 954875276826345536) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 8781388851895389683734) (lf 139104127639757) (lf 139104127639757)) (lf 918817891968114712)) (node (node (lf 126455045701766) (lf 1134992876326354972) (lf 126455045701766) (lf 126455045701766)) (node (lf 47834326425623) (lf 10402529294) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672121417788) (lf 9445624769733565399078) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 112163272884264))) (node (node (node (lf 1089541) (lf 1008922871206674499) (lf 1089541) (lf 1089541)) (node (lf 35737953558553) (lf 1008922871206674472) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045)) (node (lf 3522863) (lf 9003074076237361938520) (lf 3522863) (lf 3522863))) (node (node (lf 117110136348821) (lf 1008889885857513496) (lf 117110136348821) (lf 117110136348821)) (node (lf 680003) (lf 1144031961552699438) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 828753594659684366) (lf 7852630117) (lf 7852630117)) (lf 3309923)) (node (node (lf 85837127663780156267462668) (lf 810733698323644444) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7449747527) (lf 16912449600) (lf 7449747527) (lf 7449747527)) (node (lf 2105577) (lf 8560036937906308562980) (lf 2105577) (lf 2105577)) (lf 89620667007004)) (node (node (lf 61026049777679) (lf 9298167905236374257692) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061472918) (lf 828752499644497956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106302) (lf 891813886658396216) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 117658683621420))) (node (node (node (lf 4765048839) (lf 1144037461594194016) (lf 4765048839) (lf 4765048839)) (node (lf 417835) (lf 1135006070465789996) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 1044925280483049484) (lf 8523604055) (lf 8523604055)) (lf 3375425)) (node (node (lf 84023517546408279848181766) (lf 7379508360984463310872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8412670172895966150788) (lf 109963242962996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 129749620490254) (lf 7047274567) (lf 7047274567)) (lf 3219847)) (node (node (lf 4362330137) (lf 1008892084880769052) (lf 4362330137) (lf 4362330137)) (node (lf 14430150867) (lf 9371954907919625748556) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980628) (lf 8781532974780047196196) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 10469531676)) (node (node (lf 64324987412517) (lf 10603577374) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691792317210304249880) (lf 1153059504457252902) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 972885277557784644) (lf 3195139) (lf 3195139)) (lf 139648916504622))) (node (node (node (lf 42334217805837) (lf 7526974227183351070744) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575901) (lf 1135019264605519916) (lf 4362575901) (lf 4362575901)) (node (lf 8657838161) (lf 1062957271447273484) (lf 8657838161) (lf 8657838161)) (lf 3457357)) (node (node (lf 7896026205551489900690) (lf 1134990677303099416) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 48933703852101) (lf 954863182198341686) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 8560027921910960783380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 878287699444989976)) (node (node (lf 29140078370853) (lf 8264952078723155656732) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311307530389) (lf 139653010145376) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050111280365782) (lf 9445705833427346587684) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 954870333990141982)) (node (node (lf 9002839869819446395028) (lf 116558836432926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627771322520) (lf 1153059506470518852) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162391) (lf 972886377069412422) (lf 3162391) (lf 3162391)) (lf 1008906378532118582)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015642742935) (lf 116553870213160) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956932425629850) (lf 1130533263338471512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309863) (lf 1153040260453302352) (lf 3309863) (lf 3309863))) (node (node (lf 86321931657363) (lf 900803493189976088) (lf 86321931657363) (lf 86321931657363)) (node (lf 8523341871) (lf 116553870213166) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 747687700647411726) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 14564139161) (lf 138548666662936) (lf 14564139161) (lf 14564139161)) (node (lf 44535388872717) (lf 1144026463994478656) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 8560181045397803286550) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 1008895936929988632)) (node (node (lf 57728185999399) (lf 109961632350236) (lf 57728185999399) (lf 57728185999399)) (node (lf 103366625961301253300994070) (lf 138004279394318) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445872513900345000124) (lf 1107976775717748774) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 548904))) (node (node (node (lf 4630814725) (lf 1135023662652096579) (lf 4630814725) (lf 4630814725)) (node (lf 31339638497305) (lf 15033172008) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832804045) (lf 1153056753127964699) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 8781713156148537688168) (lf 3424565) (lf 3424565))) (node (node (lf 7822230218758660702340) (lf 819738698689396760) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1728707) (lf 16912449582) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1071947978161569806) (lf 16443580645) (lf 16443580645)) (lf 3309929)) (node (node (lf 120958896808090) (lf 918820090991149084) (lf 120958896808090) (lf 120958896808090)) (node (lf 7449698375) (lf 112163608428616) (lf 7449698375) (lf 7449698375)) (node (lf 9224480056519836713138) (lf 828752496758816804) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89620667170844)) (node (node (lf 91277957943849737030778894) (lf 9372080982320913285148) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106603593) (lf 90170356006948) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105473) (lf 8707908139066776682552) (lf 2105473) (lf 2105473)) (lf 1335340))) (node (node (node (lf 11208417415) (lf 17046986878) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 109955995140140) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 882796790993436684) (lf 8523603999) (lf 8523603999)) (lf 3522881)) (node (node (lf 87421443301511) (lf 7379517368183718068248) (lf 87421443301511) (lf 87421443301511)) (node (lf 1035945575462789314) (lf 9371864822732938641460) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1062977062656868366) (lf 7986798631) (lf 7986798631)) (lf 3441021)) (node (node (lf 6509797401) (lf 819740897712652316) (lf 6509797401) (lf 6509797401)) (node (lf 46734814781461) (lf 117661971955796) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041811574325428) (lf 8707755005684329529380) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 89620801224734)) (node (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 1153059505665212472) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 1153029265336959044) (lf 3449251) (lf 3449251)) (lf 918833285130903604))) (node (node (node (lf 3154370575) (lf 9297861658262689251352) (lf 3154370575) (lf 3154370575)) (node (lf 8389107765) (lf 1144030862041055276) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 118753162035212) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244369)) (node (node (lf 1677910037) (lf 109961363914776) (lf 1677910037) (lf 1677910037)) (node (lf 13490512069) (lf 109963377180726) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 9002839851673342902292) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 89620398538776)) (node (node (lf 98967120789636) (lf 7527091322972686172188) (lf 98967120789636) (lf 98967120789636)) (node (lf 134704738771093) (lf 137998641561612) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050110474928310) (lf 9076861023945032040484) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 1008913529518686238)) (node (node (lf 31339772796967) (lf 9371954882630858309662) (lf 31339772796967) (lf 31339772796967)) (node (lf 778315) (lf 1062958374113345606) (lf 778315) (lf 778315)) (node (lf 3375389) (lf 1107994367903793222) (lf 3375389) (lf 3375389)) (lf 1135007169977540662)))) (node (node (node (node (lf 1597573) (lf 963882476215304259) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651925142) (lf 139646432968744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 1153059507812696152) (lf 8389402717) (lf 8389402717)) (node (lf 3391789) (lf 1071986461069115472) (lf 3391789) (lf 3391789))) (node (node (lf 117110136283283) (lf 1008889885857480728) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325151) (lf 138546787123246) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 90165322481678) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 1286299) (lf 711654505984540700) (lf 1286299) (lf 1286299)) (node (lf 130306960629957) (lf 1144030862041055296) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 8560262110191096102934) (lf 17114718443) (lf 17114718443)) (lf 13087473688)) (node (node (lf 3154485291) (lf 112160655638556) (lf 3154485291) (lf 3154485291)) (node (lf 119311441649815) (lf 1130511268542185492) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457138711704186634747998) (lf 9076861025044543668262) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 100066497314860))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (node (lf 101717107974297) (lf 17046683688) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832738461) (lf 140746078404620) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 9076870070726705397868) (lf 3178809) (lf 3178809))) (node (node (lf 47830433718291) (lf 954846689523777560) (lf 47830433718291) (lf 47830433718291)) (node (lf 97926681115941660810297348) (lf 9371765743541136310324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 108857020432398) (lf 15906676933) (lf 15906676933)) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 10469310492) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12322848423588385046542) (lf 138551887888456) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68727329169461) (lf 9002839860469435924516) (lf 68727329169461) (lf 68727329169461)) (lf 900827138327379996)) (node (node (lf 12148170899) (lf 918821190502776862) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 1153059504323035172) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926889394241) (lf 9076861034940148318264) (lf 70926889394241) (lf 70926889394241)) (lf 139646432993324))) (node (node (node (lf 1646727) (lf 1144052852273938499) (lf 1646727) (lf 1646727)) (node (lf 1564843) (lf 123151745286188) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1153012772662198284) (lf 17114587351) (lf 17114587351)) (lf 3227973)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (node (lf 1035945575395639430) (lf 123157382692916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1108015258624950286) (lf 15638257863) (lf 15638257863)) (lf 3359103)) (node (node (lf 1297089471254331416) (lf 963856087935991836) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 51132995510293) (lf 138552693194836) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826975162455) (lf 972867685371740196) (lf 69826975162455) (lf 69826975162455)) (lf 89620801388574)) (node (node (lf 103916265447573) (lf 954849988058808350) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622493337) (lf 972885279906660420) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195149) (lf 9445705851019532632132) (lf 3195149) (lf 3195149)) (lf 1008905279020490804))) (node (node (node (lf 3422724115) (lf 711652307095502872) (lf 3422724115) (lf 3422724115)) (node (lf 12685058205) (lf 1144037459110920236) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668568) (lf 134148203872268) (lf 140752589668568) (lf 140752589668568)) (lf 3424597)) (node (node (lf 48932092846103) (lf 9298077831044803428376) (lf 48932092846103) (lf 48932092846103)) (node (lf 15638012101) (lf 117659958689846) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 1153002877057892372) (lf 16040960235) (lf 16040960235)) (lf 89620398587928)) (node (node (lf 1026919682161262724) (lf 100066027552796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9003002018649834406036) (lf 138004682096652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072827) (lf 828753596270444582) (lf 2072827) (lf 2072827)) (lf 1134996726899245086)) (node (node (lf 30239992635415) (lf 360488) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 1153059506604736582) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 9445705852119044259910) (lf 3490077) (lf 3490077)) (lf 116561319460928)))) (node (node (node (node (lf 1597575) (lf 13691543628) (lf 1597575) (lf 1597575)) (node (lf 35737953558581) (lf 13422362664) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 1130534363923857512) (lf 6241820701) (lf 6241820701)) (node (lf 3359023) (lf 1108016358136594512) (lf 3359023) (lf 3359023))) (node (node (lf 99516071190661) (lf 83567179038744) (lf 99516071190661) (lf 99516071190661)) (node (lf 1597507) (lf 13690830894) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1071946878649925646) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 129757137707210) (lf 1144031961552699456) (lf 129757137707210) (lf 129757137707210)) (node (lf 1958121) (lf 6789149506826970382372) (lf 1958121) (lf 1958121)) (lf 734173611149213724)) (node (node (lf 11068532865973856059404) (lf 9298113862040845713436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076798002144061571270) (lf 1153059503249293332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457101795695841518534718) (lf 7305793459875714990136) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 112161125400620))) (node (node (node (lf 2617368583) (lf 15033983072) (lf 2617368583) (lf 2617368583)) (node (lf 12416630936) (lf 376876) (lf 12416630936) (lf 12416630936)) (node (lf 794719) (lf 882795691481792524) (lf 794719) (lf 794719)) (lf 3473723)) (node (node (lf 47832447049751) (lf 1134990677302951960) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412670172896167502018) (lf 12080119860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1098987168514752526) (lf 15369543845) (lf 15369543845)) (lf 3309943)) (node (node (lf 122058542669978) (lf 85766202294300) (lf 122058542669978) (lf 122058542669978)) (node (lf 6510223433) (lf 9298113888429124780108) (lf 6510223433) (lf 6510223433)) (node (lf 139104664461525) (lf 882795692287361060) (lf 139104664461525) (lf 139104664461525)) (lf 954870333855924252)) (node (node (lf 31339638579237) (lf 1008893184392396830) (lf 31339638579237) (lf 31339638579237)) (node (lf 103971162662587912732344344) (lf 1130522264866586662) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249050849) (lf 7969885260326791331908) (lf 17249050849) (lf 17249050849)) (lf 116553870237742))) (node (node (node (lf 109961364422788) (lf 6641530511643681980440) (lf 109961364422788) (lf 109961364422788)) (node (lf 2056363) (lf 1008916274136809516) (lf 2056363) (lf 2056363)) (node (lf 6510338137) (lf 1107986671322202124) (lf 6510338137) (lf 6510338137)) (lf 3211591)) (node (node (lf 118208171532423) (lf 954846689523925016) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259987013) (lf 139650057355316) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 6789140490831622602772) (lf 16040911015) (lf 16040911015)) (lf 3473791)) (node (node (lf 1351843) (lf 1144000075715166236) (lf 1351843) (lf 1351843)) (node (lf 102762974726248130400632852) (lf 138552827412566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421687) (lf 1098968476817162276) (lf 140204310421687) (lf 140204310421687)) (lf 918823944785068062)) (node (node (lf 134702322458773) (lf 1134993975837982750) (lf 134702322458773) (lf 134702322458773)) (node (lf 8265118743802991411352) (lf 1071964473856475204) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3211535) (lf 9076861041537218084932) (lf 3211535) (lf 3211535)) (lf 100066497396790))) (node (node (node (lf 1220629) (lf 7526983234382605828120) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 98960341893166) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1108013059601661964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599)) (node (node (lf 10268893333) (lf 9298113859841822457880) (lf 10268893333) (lf 10268893333)) (node (lf 630859) (lf 139650191573046) (lf 630859) (lf 630859)) (node (lf 68726792233005) (lf 7231862349700968775702) (lf 68726792233005) (lf 68726792233005)) (lf 89620398735384)) (node (node (lf 88859811120682653817520134) (lf 918820090991345692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761367) (lf 107762541953038) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 9445561719338782097446) (lf 2072701) (lf 2072701)) (lf 100066497314856)) (node (node (lf 93696104730989123407757334) (lf 1008905279020367912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 138004547862608) (lf 1827019) (lf 1827019)) (node (lf 3490079) (lf 9445777909713082318918) (lf 3490079) (lf 3490079)) (lf 524323))))) (node (node (node (node (node (lf 286725) (lf 138546787147840) (lf 286725) (lf 286725)) (node (lf 135802102669479) (lf 12214255656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 138005219033168) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 1044953867785797712) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 810731499300388888) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309039) (lf 12214255662) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1153052355081388044) (lf 1876131) (lf 1876131)) (lf 3293529)) (node (node (lf 12416393365) (lf 123155503644696) (lf 12416393365) (lf 12416393365)) (node (lf 1679437) (lf 963882476215304256) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 7969822184643240591382) (lf 16980484325) (lf 16980484325)) (lf 918841536568459288)) (node (node (lf 1035927981061849222) (lf 1144000075715313692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232641372183) (lf 8255045646) (lf 52232641372183) (lf 52232641372183)) (node (lf 114852565098911132447113276) (lf 1044926379995037734) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 116561319460904))) (node (node (node (lf 1409392645) (lf 1008922877850550356) (lf 1409392645) (lf 1409392645)) (node (lf 31339772715033) (lf 14227767336) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305037) (lf 1130537662861443182) (lf 15101305037) (lf 15101305037)) (node (lf 3277107) (lf 9076861052532334362712) (lf 3277107) (lf 3277107))) (node (node (lf 6641530511650192507012) (lf 10200907800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1614019) (lf 15033172014) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 891803990382395406) (lf 7315693637) (lf 7315693637)) (lf 3178857)) (node (node (lf 103364630364308) (lf 819740897712603164) (lf 103364630364308) (lf 103364630364308)) (node (lf 5436399631) (lf 17046683712) (lf 5436399631) (lf 5436399631)) (node (lf 140753462198504) (lf 8707610890496253411364) (lf 140753462198504) (lf 140753462198504)) (lf 107212853051420)) (node (node (lf 11142112669538808283150) (lf 9371954881531346681884) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798001593970114710) (lf 891802890870751259) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 1044936275599687736) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 123156241842220))) (node (node (node (lf 1237127) (lf 16912769148) (lf 1237127) (lf 1237127)) (node (lf 94905178124558540946620442) (lf 1144013269854748716) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1062939679260966924) (lf 6376054815) (lf 6376054815)) (lf 3408193)) (node (node (lf 87421443301523) (lf 8264952076524132401176) (lf 87421443301523) (lf 87421443301523)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 134148203872270) (lf 7047274535) (lf 7047274535)) (lf 3375485)) (node (node (lf 6509813785) (lf 10469343260) (lf 6509813785) (lf 6509813785)) (node (lf 14295916691) (lf 138552156323916) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980596) (lf 891802891542118436) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 13087506460)) (node (node (lf 31339638464533) (lf 1144001175226794014) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509781) (lf 1130511270958104632) (lf 123709622509781) (lf 123709622509781)) (node (lf 3219847) (lf 1044942872669454404) (lf 3219847) (lf 3219847)) (lf 819754099167117364))) (node (node (node (lf 9887797112474035109892) (lf 7895909108658213191704) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8389140541) (lf 1144026463994478636) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095537232) (lf 1153029265336860684) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3490125)) (node (node (lf 7896026202252887867526) (lf 1143997876692058136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57729796874309) (lf 1008906378532094006) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 8781388850795878055956) (lf 1908841) (lf 1908841)) (lf 734173610880778264)) (node (node (lf 24741763391493) (lf 98966515908636) (lf 24741763391493) (lf 24741763391493)) (node (lf 121510599237781) (lf 9372081019704308629600) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144050111280365750) (lf 8707908128071660404772) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 963857187447791646)) (node (node (lf 9002857884217955877012) (lf 117658348077086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 108862053679174) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 1044943972181082182) (lf 3211543) (lf 3211543)) (lf 12215148598)))) (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (node (lf 135801968320663) (lf 123151745286184) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1130534362850115672) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 1062977062656868432) (lf 3326247) (lf 3326247))) (node (node (lf 99516071190675) (lf 918817891967893528) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341855) (lf 117653516058670) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 828752495148040206) (lf 1892515) (lf 1892515)) (lf 3440987)) (node (node (lf 972878684850667668) (lf 139648178307096) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 59928820162573) (lf 963886874261880896) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 9002902903167637831702) (lf 1957999) (lf 1957999)) (lf 1008913529116033048)) (node (node (lf 57728185999397) (lf 9298059818845317169180) (lf 57728185999397) (lf 57728185999397)) (node (lf 103367511432038939215151126) (lf 129752774836238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513899808129212) (lf 1153012772662542374) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 138551552344104))) (node (node (node (lf 1220741) (lf 1135023667417153620) (lf 1220741) (lf 1220741)) (node (lf 35737953443865) (lf 1135030259721961512) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353237) (lf 1153059509825962102) (lf 16980353237) (lf 16980353237)) (node (lf 3522869) (lf 9076861061328427384936) (lf 3522869) (lf 3522869))) (node (node (lf 7822230220957683957892) (lf 83567179055128) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 46734412161093) (lf 17046683694) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1153012772662198286) (lf 15638241477) (lf 15638241477)) (lf 3342697)) (node (node (lf 1302559) (lf 954848888546983964) (lf 1302559) (lf 1302559)) (node (lf 5033746447) (lf 116561655005256) (lf 5033746447) (lf 5033746447)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157)) (lf 85766403784732)) (node (node (lf 3691421747) (lf 86864505929758) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 90168208523300) (lf 48934106603545) (lf 48934106603545)) (node (lf 70927023841377) (lf 8781695115361749106744) (lf 70927023841377) (lf 70927023841377)) (lf 548908))) (node (node (node (lf 13355901063) (lf 17046683715) (lf 13355901063) (lf 13355901063)) (node (lf 1548443) (lf 112155286831148) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 891803990382395404) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 100615985504407) (lf 7527091320773662916632) (lf 100615985504407) (lf 100615985504407)) (node (lf 963880284776317062) (lf 116560312827956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 1099005860212703246) (lf 6912794663) (lf 6912794663)) (lf 3473789)) (node (node (lf 6510092317) (lf 85766202310684) (lf 6510092317) (lf 6510092317)) (node (lf 64327403610181) (lf 9298122900026426048596) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 8781541981979301953572) (lf 2023543) (lf 2023543)) (lf 86865915248670)) (node (node (lf 93091568025198314593337380) (lf 8264961087021922041886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509721) (lf 1130512371275055172) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 8560262135479863541828) (lf 3514795) (lf 3514795)) (lf 954870335466537012))) (node (node (node (lf 9961448981879698046982) (lf 9371648634557661675544) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4094009373) (lf 14362001452) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095064) (lf 127550328799244) (lf 123709958095064) (lf 123709958095064)) (lf 3293521)) (node (node (lf 48929945346069) (lf 7822338305145354944536) (lf 48929945346069) (lf 48929945346069)) (node (lf 14564270279) (lf 8265060179407863906358) (lf 14564270279) (lf 14564270279)) (node (lf 1621353597059530792) (lf 9076626827968315326484) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 89620398571544)) (node (node (lf 125356406513826) (lf 7822239228152575868956) (lf 125356406513826) (lf 125356406513826)) (node (lf 134704470204565) (lf 138001997414412) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372058511608756486326) (lf 9445795905419894161444) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 10940039198)) (node (node (lf 31339772698647) (lf 138549069316126) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 1130533262130511942) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3391773) (lf 1153030364848586822) (lf 3391773) (lf 3391773)) (lf 109962102112320)))) (node (node (node (node (lf 1138823) (lf 1008918477656555596) (lf 1138823) (lf 1138823)) (node (lf 9076626847213796245654) (lf 918844280247222312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 1062977065811017832) (lf 6510321693) (lf 6510321693)) (node (lf 3440941) (lf 1099008059235991632) (lf 3440941) (lf 3440941))) (node (node (lf 86321931657349) (lf 10200875032) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362592313) (lf 139646432968750) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 972867685371379726) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 1302683) (lf 6641539521041959993372) (lf 1302683) (lf 1302683)) (node (lf 1062970472097464516) (lf 1008923970718318656) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718439) (lf 9003056025554968707094) (lf 17114718439) (lf 17114718439)) (lf 1134990677303123992)) (node (node (lf 59926403915789) (lf 9371864809538799108124) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415255) (lf 81372115501076) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457138711704186634747966) (lf 9445795906519405789222) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 10939269164))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (node (lf 101717040857240) (lf 1144052852273938472) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353181) (lf 1153002877057400844) (lf 16980353181) (lf 16980353181)) (node (lf 3359035) (lf 9445804952201567518828) (lf 3359035) (lf 3359035))) (node (node (lf 47830836387863) (lf 963853888912736280) (lf 47830836387863) (lf 47830836387863)) (node (lf 117111747322053) (lf 918833285130879028) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 972886377069330446) (lf 15906676901) (lf 15906676901)) (lf 3195253)) (node (node (lf 104464276209814) (lf 1144000075715117084) (lf 104464276209814) (lf 104464276209814)) (node (lf 12322920488879407054862) (lf 139651399532616) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13724904574675183108148) (lf 9076626836764408348708) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 918823944650850332)) (node (node (lf 16308936883) (lf 1008893184392364062) (lf 16308936883) (lf 16308936883)) (node (lf 53332287332377) (lf 1130511269750145062) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067261) (lf 9076897063737167347768) (lf 17249067261) (lf 17249067261)) (lf 98966985670702))) (node (node (node (lf 1253509) (lf 5829873772398985314328) (lf 1253509) (lf 1253509)) (node (lf 2056383) (lf 524332) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 882806686598234124) (lf 14967038111) (lf 14967038111)) (lf 3260741)) (node (node (lf 100615985488019) (lf 9297978751853001097240) (lf 100615985488019) (lf 100615985488019)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1153051255569743886) (lf 15638257831) (lf 15638257831)) (lf 3383707)) (node (node (lf 303139) (lf 1008892084880785436) (lf 303139) (lf 303139)) (node (lf 64327135043605) (lf 139652204838996) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 1044925280483409956) (lf 69826975031351) (lf 69826975031351)) (lf 86865915412510)) (node (node (lf 101716973625493) (lf 963857187447767070) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307448473) (lf 1130522266879852612) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244301) (lf 8707908145663846449220) (lf 3244301) (lf 3244301)) (lf 12080144436))) (node (node (node (lf 5570207763) (lf 6641539518842936737816) (lf 5570207763) (lf 5570207763)) (node (lf 16980091061) (lf 16912449580) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652184) (lf 140746078945292) (lf 140752589652184) (lf 140752589652184)) (lf 3539285)) (node (node (lf 3825410069) (lf 9371864807339775852568) (lf 3825410069) (lf 3825410069)) (node (lf 15638143177) (lf 123157516910646) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234301610) (lf 9076861015148939018260) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 83567380381720)) (node (node (lf 1368103) (lf 9297978754052024352796) (lf 1368103) (lf 1368103)) (node (lf 9002984002601856041108) (lf 138005084798988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089211) (lf 8707691956389057855526) (lf 2089211) (lf 2089211)) (lf 1134993975838007326)) (node (node (lf 65424633159703) (lf 4295344168) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 127553751547984) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 8707908146763358076998) (lf 3522845) (lf 3522845)) (lf 123156241842240)))) (node (node (node (node (lf 1335443) (lf 13690830915) (lf 1335443) (lf 1335443)) (node (lf 31339772813353) (lf 1008918473160097832) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369933) (lf 1130537662458789992) (lf 8389369933) (lf 8389369933)) (node (lf 3408175) (lf 1153052355081388112) (lf 3408175) (lf 3408175))) (node (node (lf 117108257235077) (lf 918817891967926296) (lf 117108257235077) (lf 117108257235077)) (node (lf 565315) (lf 1144026463994478638) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1098968476816801806) (lf 7315726437) (lf 7315726437)) (lf 3162467)) (node (node (lf 1946329101) (lf 8264852999531353325596) (lf 1946329101) (lf 1946329101)) (node (lf 129757137707204) (lf 15033172032) (lf 129757137707204) (lf 129757137707204)) (node (lf 2105583) (lf 7305658340891777351716) (lf 2105583) (lf 2105583)) (lf 878288799225069596)) (node (node (lf 90673421238057828838834188) (lf 9371900838335818137628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8191327264458147414166) (lf 1130511268676403222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310388959) (lf 882806687403638840) (lf 140204310388959) (lf 140204310388959)) (lf 112163272884268))) (node (node (node (lf 4764852231) (lf 1135030262339436640) (lf 4764852231) (lf 4764852231)) (node (lf 12416614552) (lf 98960341893164) (lf 12416614552) (lf 12416614552)) (node (lf 8523620447) (lf 891802890870751244) (lf 8523620447) (lf 8523620447)) (lf 3506491)) (node (node (lf 84022336846697872777953286) (lf 1143997876691910680) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7822338331541218279556) (lf 1135006070465888308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1153030364848504846) (lf 1892455) (lf 1892455)) (lf 3342711)) (node (node (lf 2080612377) (lf 918820090991181852) (lf 2080612377) (lf 2080612377)) (node (lf 53331750395977) (lf 9371900864724097204300) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461493) (lf 7969876235535350530084) (lf 139104664461493) (lf 139104664461493)) (lf 1008895937198424092)) (node (node (lf 31339638579221) (lf 10603560990) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691792317210438565912) (lf 1062940781927301158) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141304291885280) (lf 8560181070686570725444) (lf 141304291885280) (lf 141304291885280)) (lf 123156241842222))) (node (node (node (lf 1006739467) (lf 6715317487938654404632) (lf 1006739467) (lf 1006739467)) (node (lf 9224227824150015983770) (lf 13422362668) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8657838173) (lf 1153022668266995724) (lf 8657838173) (lf 8657838173)) (lf 3260743)) (node (node (lf 118209782210711) (lf 963853888912883736) (lf 118209782210711) (lf 118209782210711)) (node (lf 48933703852103) (lf 9372080995515052818484) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 7305649324896429572116) (lf 16577781959) (lf 16577781959)) (lf 3506559)) (node (node (lf 1368227) (lf 6715425576528734748700) (lf 1368227) (lf 1368227)) (node (lf 102762974708232082422267924) (lf 139652339056726) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310323415) (lf 1107975676206120996) (lf 140204310323415) (lf 140204310323415)) (lf 918821190502998046)) (node (node (lf 6936804533563976614036) (lf 109961766567966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905638552) (lf 1130534361507938372) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195157) (lf 9445795923012080205892) (lf 3195157) (lf 3195157)) (lf 900819991971561526))) (node (node (node (lf 46730922074131) (lf 86871619387416) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362592311) (lf 1008905279020367918) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1153049056546455564) (lf 1892581) (lf 1892581)) (lf 3490135)) (node (node (lf 101715094462613) (lf 9371900836136794882072) (lf 101715094462613) (lf 101715094462613)) (node (lf 876619) (lf 918844280247222336) (lf 876619) (lf 876619)) (node (lf 13429788191944845590604) (lf 7305649325995941199894) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 83567380529176)) (node (node (lf 88859811120685952352403462) (lf 954848888547180572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 65426915254343) (lf 138001863180302) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926889558125) (lf 882796791798988838) (lf 70926889558125) (lf 70926889558125)) (lf 10939269160)) (node (node (lf 135802102669491) (lf 12080021544) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056415) (lf 130852286480464) (lf 2056415) (lf 2056415)) (node (lf 3522847) (lf 9076861042636729712710) (lf 3522847) (lf 3522847)) (lf 1335360))))) (node (node (node (node (node (lf 548871) (lf 139648916504640) (lf 548871) (lf 548871)) (node (lf 135802102669463) (lf 109955995140136) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 140754333728848) (lf 2056395) (lf 2056395)) (node (lf 3211559) (lf 1062968266563715152) (lf 3211559) (lf 3211559))) (node (node (lf 83417800140907063963435012) (lf 819738698689347608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523341879) (lf 1144014369366392878) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 738671705165299726) (lf 1925351) (lf 1925351)) (lf 3342681)) (node (node (lf 14563877013) (lf 9298167903037351002136) (lf 14563877013) (lf 14563877013)) (node (lf 59928551710789) (lf 1008918473160097856) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676941) (lf 891795194960723990) (lf 15906676941) (lf 15906676941)) (lf 954846689523949592)) (node (node (lf 31338833174565) (lf 7527172387765978988572) (lf 31338833174565) (lf 31338833174565)) (node (lf 65426780905495) (lf 16844980238) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131228) (lf 1062940778772955174) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 123156241842216))) (node (node (node (lf 4630618117) (lf 14227767363) (lf 4630618117) (lf 4630618117)) (node (lf 35737953542185) (lf 1008923970718318632) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980386013) (lf 1153059509289091182) (lf 16980386013) (lf 16980386013)) (node (lf 3375413) (lf 9445831962804215513176) (lf 3375413) (lf 3375413))) (node (node (lf 7822122132367603810436) (lf 1134990677302935576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1630403) (lf 1135030259721961518) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 91264834125838) (lf 7852564549) (lf 7852564549)) (lf 3211625)) (node (node (lf 120956816408724) (lf 85766202261532) (lf 120956816408724) (lf 120956816408724)) (node (lf 6376005647) (lf 1144052852273938496) (lf 6376005647) (lf 6376005647)) (node (lf 7986913395) (lf 8781397866791225835556) (lf 7986913395) (lf 7986913395)) (lf 89620667023388)) (node (node (lf 11142328850567594852390) (lf 138548935098396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1777753) (lf 891802894427799588) (lf 1777753) (lf 1777753)) (node (lf 9445881521099197104318) (lf 1062950674377605176) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 123151745310764))) (node (node (node (lf 1368199) (lf 16912449603) (lf 1368199) (lf 1368199)) (node (lf 1564861) (lf 100059853537324) (lf 1564861) (lf 1564861)) (node (lf 1040479) (lf 1071946878649925644) (lf 1040479) (lf 1040479)) (lf 3473729)) (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (node (lf 5839069255) (lf 8265060178308352278580) (lf 5839069255) (lf 5839069255)) (node (lf 7449927751) (lf 140746078945294) (lf 7449927751) (lf 7449927751)) (lf 3391869)) (node (node (lf 6510092319) (lf 1134992876326191132) (lf 6510092319) (lf 6510092319)) (node (lf 14430134419) (lf 139651667968076) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513849524) (lf 7969885242734605287460) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1135014318951071772)) (node (node (lf 64325255864357) (lf 810734798640676894) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441764553) (lf 1130522266074546232) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260675) (lf 1098986069003206724) (lf 3260675) (lf 3260675)) (lf 98966985769012))) (node (node (node (lf 9887797121271134789636) (lf 8264843990133075312664) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4094074925) (lf 1008922871206674476) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490649) (lf 1044943972181000204) (lf 141302345490649) (lf 141302345490649)) (lf 3408207)) (node (node (lf 7896026205551489900678) (lf 7822320290746845429784) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57730333745221) (lf 12214337590) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 6789149498030877360148) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 711652308504789016)) (node (node (lf 55528357437477) (lf 9371756723147742019612) (lf 55528357437477) (lf 55528357437477)) (node (lf 134704738771141) (lf 139654889193596) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050111280234678) (lf 8781695104366632828964) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1008895937332641822)) (node (node (lf 9002857885867424645268) (lf 123155906297886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 138001997496390) (lf 761939) (lf 761939)) (node (lf 3277079) (lf 1062958370958999622) (lf 3277079) (lf 3277079)) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 954875276826345539) (lf 1204357) (lf 1204357)) (node (lf 7010591510958326464662) (lf 524328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1130537661385048152) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 1108013059601662032) (lf 3457321) (lf 3457321))) (node (node (lf 117108257235091) (lf 954846689523728408) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292319) (lf 123151745286190) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 882795691481792526) (lf 1990891) (lf 1990891)) (lf 3490139)) (node (node (lf 237595) (lf 9372080980121890029592) (lf 237595) (lf 237595)) (node (lf 59928551661581) (lf 1008922871206674496) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 972859988790345750) (lf 7449960495) (lf 7449960495)) (lf 10939990040)) (node (node (lf 1333122668064743460) (lf 7822338307344378200092) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 135804250415315) (lf 130852286480398) (lf 135804250415315) (lf 135804250415315)) (node (lf 9335178535360133824700) (lf 8707908129171172032550) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 10939121708))) (node (node (node (lf 1351813) (lf 1144030862041055299) (lf 1351813) (lf 1351813)) (node (lf 11511025036863824265240) (lf 1144037459110920232) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832803997) (lf 90162369511436) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 9445795942803289505896) (lf 3408183) (lf 3408183))) (node (node (lf 7822230220957885309060) (lf 900803493190025240) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97926681115943860034904130) (lf 819754092523339828) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 1044936275599491086) (lf 15638241445) (lf 15638241445)) (lf 3195245)) (node (node (lf 2080563215) (lf 963856087935942684) (lf 2080563215) (lf 2080563215)) (node (lf 7449665551) (lf 117661166649416) (lf 7449665551) (lf 7449665551)) (node (lf 68727329415253) (lf 8707691955289546227748) (lf 68727329415253) (lf 68727329415253)) (lf 107212853215260)) (node (node (lf 92487031301390908245950482) (lf 86865713889310) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348809) (lf 137999715794980) (lf 53332287348809) (lf 53332287348809)) (node (lf 70927023841345) (lf 9003056044246666379320) (lf 70927023841345) (lf 70927023841345)) (lf 138549404860460))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (node (lf 2056381) (lf 116553870213164) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 91264834125836) (lf 17114603743) (lf 17114603743)) (lf 3178821)) (node (node (lf 118208171548823) (lf 7896026202248525037592) (lf 118208171548823) (lf 118208171548823)) (node (lf 1035937878814244998) (lf 117659824472116) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1153049056546455566) (lf 16040927463) (lf 16040927463)) (lf 3506557)) (node (node (lf 6510092313) (lf 918820090991198236) (lf 6510092313) (lf 6510092313)) (node (lf 48933972254741) (lf 123159530176596) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975260759) (lf 9002902910864219226148) (lf 69826975260759) (lf 69826975260759)) (lf 89620801241118)) (node (node (lf 93091568025198314593337364) (lf 100066161770526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441666201) (lf 107762542051396) (lf 119311441666201) (lf 119311441666201)) (node (lf 3547567) (lf 8707836088069808390212) (lf 3547567) (lf 3547567)) (lf 963869282075697204))) (node (node (node (lf 1204243) (lf 711652306692849688) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 15033172012) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 129749620490252) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375445)) (node (node (lf 3825410071) (lf 7896125281440327368728) (lf 3825410071) (lf 3825410071)) (node (lf 15638012103) (lf 112162400469046) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 9445615752638705991700) (lf 128108541542600) (lf 128108541542600)) (lf 83567380365336)) (node (node (lf 125355399856260) (lf 7896026204447548293148) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002018649834406084) (lf 16844980236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1024123) (lf 9076870031144286797860) (lf 1024123) (lf 1024123)) (lf 10603749406)) (node (node (lf 65424767508519) (lf 139648580960286) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 1071965573368102982) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 8560262136579375169606) (lf 3440925) (lf 3440925)) (lf 112161125400640)))) (node (node (node (node (lf 1204359) (lf 1008918473160097859) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651826838) (lf 963880277192015912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 1130533264412213352) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 1108015258624950352) (lf 3457325) (lf 3457325))) (node (node (lf 99516339658901) (lf 83565971079192) (lf 99516339658901) (lf 99516339658901)) (node (lf 8657575993) (lf 13422362670) (lf 8657575993) (lf 8657575993)) (node (lf 1990819) (lf 1044925280483049486) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 1269907) (lf 711654507326717980) (lf 1269907) (lf 1269907)) (node (lf 120960038027460) (lf 14362001472) (lf 120960038027460) (lf 120960038027460)) (node (lf 139654017663206) (lf 9076861016248450646038) (lf 139654017663206) (lf 139654017663206)) (lf 1135014318682636312)) (node (node (lf 11068316684945203691532) (lf 7896161312436369653788) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 122609976533143) (lf 1130522263658627092) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711704186634616894) (lf 9076870032243798425638) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 109962102112300))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (node (lf 12416630964) (lf 4295344172) (lf 12416630964) (lf 12416630964)) (node (lf 1826911) (lf 747687700647411724) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 9076897092324469669996) (lf 3391803) (lf 3391803))) (node (node (lf 47832447000599) (lf 1008889885857529880) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377247941) (lf 954862082686713908) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1044943972181000206) (lf 16443547845) (lf 16443547845)) (lf 3277173)) (node (node (lf 122056462254230) (lf 85764994334748) (lf 122056462254230) (lf 122056462254230)) (node (lf 5436448841) (lf 8265096220299510841420) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 9445561718239270469668) (lf 139104664576213) (lf 139104664576213)) (lf 918841536836894748)) (node (node (lf 12282388627) (lf 10603528222) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 91269867634726) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304359002337) (lf 9445840952411284226104) (lf 141304359002337) (lf 141304359002337)) (lf 10939269166))) (node (node (node (lf 1646725) (lf 702645107706527768) (lf 1646725) (lf 1646725)) (node (lf 1466539) (lf 138546787123244) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 101160438923276) (lf 17114587295) (lf 17114587295)) (lf 3293509)) (node (node (lf 118208171532435) (lf 9371765728147973521432) (lf 118208171532435) (lf 118208171532435)) (node (lf 44535120453701) (lf 9371954894725486215220) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1153052355081388046) (lf 16577847527) (lf 16577847527)) (lf 3408255)) (node (node (lf 319523) (lf 10469359644) (lf 319523) (lf 319523)) (node (lf 102762974726248130400632900) (lf 9372081013107238862932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13798700558169410289718) (lf 1062939679261327396) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 107212987432990)) (node (node (lf 134702591025317) (lf 1008893184392560670) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622395033) (lf 1130531062973005892) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260685) (lf 9003056050843736145988) (lf 3260685) (lf 3260685)) (lf 13087703092))) (node (node (node (lf 10134659219) (lf 711652308303462424) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 17046683692) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 1062968266563715084) (lf 942181) (lf 942181)) (lf 3359063)) (node (node (lf 5972893717) (lf 7896161310237346398232) (lf 5972893717) (lf 5972893717)) (node (lf 1044953874296258756) (lf 9371954895824997842998) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 9445795896623801139220) (lf 1941613) (lf 1941613)) (lf 810737553325326360)) (node (node (lf 30239724216359) (lf 9371765730346996776988) (lf 30239724216359) (lf 30239724216359)) (node (lf 9003002017000365523092) (lf 90162369617934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 8781478932684030279718) (lf 2056435) (lf 2056435)) (lf 13086588968)) (node (node (lf 93696104730989123407855654) (lf 123151745138728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 138004279394384) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 9003056051943247773766) (lf 3440927) (lf 3440927)) (lf 123151745310784)))) (node (node (node (node (lf 1597587) (lf 13691805772) (lf 1597587) (lf 1597587)) (node (lf 31339772813337) (lf 13690830888) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241755165) (lf 1071986464089030764) (lf 6241755165) (lf 6241755165)) (node (lf 3457327) (lf 1153055653616320592) (lf 3457327) (lf 3457327))) (node (node (lf 99516339626117) (lf 954846689523761176) (lf 99516339626117) (lf 99516339626117)) (node (lf 581699) (lf 14227767342) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1107975676205760526) (lf 7852597349) (lf 7852597349)) (lf 3195235)) (node (node (lf 33537050976269) (lf 86871887822876) (lf 33537050976269) (lf 33537050976269)) (node (lf 5436432455) (lf 1135030259721961536) (lf 5436432455) (lf 5436432455)) (node (lf 1941737) (lf 747687703466000420) (lf 1941737) (lf 1941737)) (lf 89620666974236)) (node (node (lf 25841409253391) (lf 117658213859356) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571222) (lf 1153059503383511062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310388927) (lf 8707746009480191049784) (lf 140204310388927) (lf 140204310388927)) (lf 116553870237740))) (node (node (node (lf 2617434119) (lf 1135030259721961539) (lf 2617434119) (lf 2617434119)) (node (lf 516147) (lf 1008905279020367916) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 90165322481676) (lf 6510338079) (lf 6510338079)) (lf 3522875)) (node (node (lf 84023517438318590189256710) (lf 6715425574329711493144) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8412634141899923931268) (lf 1144013269854847028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 118753162035214) (lf 7449944167) (lf 7449944167)) (lf 3449251)) (node (node (lf 4362330141) (lf 954848888547016732) (lf 4362330141) (lf 4362330141)) (node (lf 1513262256791060552) (lf 123158993305676) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664330421) (lf 8560172045895129923620) (lf 139104664330421) (lf 139104664330421)) (lf 1008913529384468508)) (node (node (lf 64325255864371) (lf 918821190502826014) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691760790363645214744) (lf 1130534359494672422) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162371) (lf 9002902928456405270596) (lf 3162371) (lf 3162371)) (lf 548910))) (node (node (node (lf 2885787659) (lf 702645109048705048) (lf 2885787659) (lf 2885787659)) (node (lf 4362575925) (lf 954875276826345516) (lf 4362575925) (lf 4362575925)) (node (lf 6510288977) (lf 972885277557686284) (lf 6510288977) (lf 6510288977)) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 1008889885857677336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57729796874311) (lf 900819985864589366) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 738671708118220820) (lf 16577781927) (lf 16577781927)) (lf 3539327)) (node (node (lf 1400995) (lf 810733699129049116) (lf 1400995) (lf 1400995)) (node (lf 102762974726246480931749908) (lf 9372081014206750490710) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310323383) (lf 8560262117887677497380) (lf 140204310323383) (lf 140204310323383)) (lf 918841536971112478)) (node (node (lf 9002857885867424759972) (lf 8265060166213724373022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 977398781112287384) (lf 1130537660042870852) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277077) (lf 9076897070334237114436) (lf 3277077) (lf 3277077)) (lf 954863182198366262))) (node (node (node (lf 29139004497941) (lf 9297870665461944008728) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592303) (lf 12080021550) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1071986461069115404) (lf 1925349) (lf 1925349)) (lf 3178841)) (node (node (lf 12416393367) (lf 117657945423896) (lf 12416393367) (lf 12416393367)) (node (lf 15772262603) (lf 963880277192015936) (lf 15772262603) (lf 15772262603)) (node (lf 16980484331) (lf 738672807629848598) (lf 16980484331) (lf 16980484331)) (lf 107212584779800)) (node (node (lf 100066766635142) (lf 1008892084880932892) (lf 100066766635142) (lf 100066766635142)) (node (lf 48934106488855) (lf 108862053597198) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672658419772) (lf 8707745999584586399782) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 109962102112296)) (node (node (lf 105015777091735) (lf 100059853537320) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 138004682096720) (lf 1826971) (lf 1826971)) (node (lf 3244321) (lf 9076870049835984470086) (lf 3244321) (lf 3244321)) (lf 548928))))))
set_option maxRecDepth 524288 in
private def p20489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ee33d86bf0d19399e1018e66840b137c10240ed80e203b40604f3d820a3cf21b1c36308153d0626982cf854e012416746af8d861aba2ecc6c10bb13cfe0838f3d805a016a786c0431e193a1e2dc844f08e118d636a8635048935566aa80491d0d3cee0f4823a9e7304d443e4f179e2e3acc69d4f37840e08ea79ac5290ac53c2e78b8f0a9dcb0e1c0f88ee49e6709d40ee46bb854e1aea6aacd551d0e3cc615384d30d770bbc167468582ba399a1bcc0fb00b50dd61ba83f106f11a061a78029077e1a0434286c30d26194435d82b308ee155a77ec0431df90e6e1f7839a9187337c6958d5b03c607244614ef381ee337a758ceb11e62356a2eec0eb19bd0eee1bd837d1de6039205fc37f053e010416486590d8219fc32d86c30bba041405f8cdf00e200a41a7808902820eea743cd551a8a3c3c7434f3183b208f22cfc02700e20d3c08e80888b3b167c2ce813a9e5f337c61f8bab023a2184093842f08520f8a796c2a505813cae07a8cde9e3303e46a94f0d9e1a132c0f48f191ab93ca621781269e4f016444a4f25825e26c2788c4d505e70bcc7884f2380520d3c03882b301823c8632786c10bc53c7e0f6817a9e27197c78985569e2f0da41b58f171a753bf67848efd0997055c265439983de07b41cc8d5c9e3b19441a786c30d020f0a78dc48b091a008277ecefd0cbd3c661ca80e49e2f129c6ad4f158c821af234fc6c30d3e11ea789c6930d753c4625684ee9d7b05740c14e878a363562265c4cb1d790816102818481fb03f47434399873233fa787c32f19253c360ab84cd02f53c2e1a48369056634ea034c0bd001601a46494f09853e13241be82c8845f3b9c6ad80471a3e011467f800d002e07b40778ea31dae337c302810706d21b040558633037208ba783c29308ae04e2751c1ed03923a8c76b4f05898a07b476b8eb91df13c0e734865a9e030dac77fc1d901553bf6349860a817f03a408581051aa6337c1bf8071017d3bee32f8ef59dea139a77cc49d09d53bde26b856d091f123c28b4ef58d261aaa779c2071ab93bc624785429d630a74253834d05650e8e15382eb1d610e861d083f907453bbe0278e469ddb14a425b84989dd70d3c1594ee59dc63b940604ee981de34aa773c4b706ce3aca727c2a51c9d02fe14f82c9017e3b960f3865c9dc713241c382c89dc3040476fc04500b5085e26e804905a1085610a8251042d3b7601c812f017d3b6e25584ee9db300e402e800a9daf055c76ac4c5007e05ea165c2a70595079e35885e683c7079c12481e29da7108c226846c9ccf013c7334ed1819e11541cf4abd813210bc1b9439187220b2a521ca35157a09bc51e4a3584ca097c1308a4281cf039c2d985b11469039e51685af145d038e073801701c5029603b80a48a97108c1e8846c8a8f152c24085469d9f109c2dd84709d9b1b3430bc6b30c2d3b2e26184ea9d93064c0d44173897605ca763c5290a893b1629484b70a893abe126824708a204ea0fec20103fa0972724c07701c115ae0d485711c91159e2b384890ad511d61228eaf0d8911ce23a83ef08e53b0e36f863f848a193431f4ec1822604aa75fc45108d93af60f7817a9d770a7c02182c88d6f1ac435b4eb99c9a1a92336c6930cd93ade1ab8eb58d9619ce35f86729d670a941788eb180620b02757c6d50c693ab613f82988aff09942bf4eab853a0ac2754c6c10cb115fe2b7857e9d4f0a7425082e505613a9625082e709d53a8e11786050d8218ca750c53f0b153a7e03b80a69d3b115c14985a69ca30a3c7284e9b88560ad418b453b8aea114c2b085a48a6f14ec29b84989d3309bc27d85829d2f1a6434d86488273045409c4e95881e0ecc232458d88621632057c5730b16163429484b1093102a6054800f015d3a4e004800306160192747c035057917162e285c2809b01347474e918da61a52747c2a7073213741694e7b8522168a276c15d09aa060a003c4bf09d9000600380011cf53a36215831a9d1700d40554e898d821a92743c07701c916a62ba85a89d0b0d0c205431389660c4c1614b8f97222e3c2054e83897600dc15f4e818d26195a301c6c30c0539fe29485688bc3086c44245c98d0e02242e485e09cfb0084030c11900c139ee25084eb1cca0aca73cc6b10d0539de15382cc9ceb0a9c1674e47854e39d2334ce470cd139d627082ce9ce7137c0c240df80ee037a050c0a10122008204ec08f013a0082094c42f025139c615382d29cdf0a9c27082d28bab1ae42ea4e6d8caa177e35885de8c5b109418b45cf8b9e18b2735c5730b1939a636186509ccf13840c246778daa19da309c6c90c2519f633b86d50d89172e2e5867a8c6319f434d86309cc7044c21a8e628b4715d42d14e658ca21b0c3534e6384ee04aa730c62b0d7e1b2a72fc6d30d89057e0af816104b917b636485ec9cbb395c14c46298d9218a272dc2a90556102a72cc3410719263613282631319395e36386449cab09cc04b8e3a9ca704ac09382730155394608a80cd0271393e25b82c09c9b1b043024e4b8dbe1a7614c864b8b9e192a311c5cf0c4517062e0869d08f5392672185989c8f1acc36d4e458352390e36d861f8d66187a30dc6d50c35390608a813a8d8f1b243634e3f8dba17ee34d85fa8da71b543694e3d8da61b5432145cd8b9a17ca094c113013204a271dc1130251) (ReplayFast.packedGroup 6 0x3c2a059c00701d22eac05880b31926014c09789dd026e115422883e0816701a40c18157000e35546a284c31e7e0bc469d8c3f1926009c273829f0d4e1a9436186c10b86196476c80b3059102fe0038d451aaa34ac07682d505b634ec7958031054a34ac074836905820af424284b3069602fa076c1831a56001c6a280ed1e550e1e2f9824505ef1a6c31e41839a3e011c7ab40bf81de33fa034cd55093e12846ad8ee71a75001e0348d551a8a130c14f80bf1aa60b84003810501f634ac67f837f0592197c349860b0306347c0c58f1e8307011c0ae8183017e354c6aa8d4505c201a400380fb19fe0dfc261829f0592197435885e7020a34ac6ae81f1018608360978c92800f35546a280bf1aa60b8403484e5041a23ac17b8007040a001c6aa82e1005a130c14f804500ee0eec164865f0cb21a4c36086ab0cfe0efc1a480ab03b2356c24f84e6800f1c3c3898d5505c234ac0c58efd1aba001c35286c10c0a3c7c2ce8cfe800f355417084c30a06135c003422f82ae0a7c302865902f60b240f4837b01c9083605f8d451aa6347c023815d041a33fc1bf88ff03060e82106c0bf1aaa35146a982e11a3e011c034802d175601dc10686590d8219fc7398d5d06fa23fc1df83491d3e394c1f8839a841b011c6aa82e109860a7c1648f0906f6357410680e4817f01a46aa8d45020e02fc16a82db1a760a941b48e8f1d661214259834b040a01a401681071a8a02fc16a8d5505b634ec1b48eb309660f8c1c38d1f07be11341bd82a51d1e1094242834b19fe2ebc5d58d2b031607b478f88d30c120854358838f0bce08bc20580c1060201bc0104387808e016a1a5c02d008a01dc74f802108660616180831a817f041c0c28d1f01da34ac05f820599fe2eac649812f10fa04d4147823a817f061468f80ed1a56041c47582f1017e35542618f0f1ab208ec0ff8efb187e011469d8d5509860a7c5d582c906f6392409d83ef07f60c5c478830f0a32355a0c2c0471ea903b605f81071aaa130c0c584eb0d4a1b043028f1f19fe011403b8f0c817f355424d84a11e2d01a66aa8d4500d20b840c28cdf09860a7c07680ff19fe02fc1bf8d3b05920a9401886590d8219fc1df834906a2356c25b8ba881db35546a2806905c20e9c0c28cdf09860a7c27288eb05ee081467f837f0592197435885e71e7603b2102c2051e6e3572102c0310e263554170837d1e12196c32c86c30d82174c33f83bf06920d446ad84b70695080608e806480d3354c6aa8d4500d20b6c69d8ee71ab6061408582051a3e337c2618bab0bd233fc0388c930562357411d812f04023ce2158c527070e07d41c64069830a354c1028d1f19be35141588cff1aa6042c47582f11a7600a46aa84a100e2130c11d81e909ce055c14f86a70d4a1b0c36085c30bc601a2158cd4519be3554261829f0562356c24f85e91a7600a41aa82b3175b3bd432b45e980620bc477042b19a8a06146aa84c31dce34ec25084e71aaa042c66f8ee71a7600a425084c3053e2eac35386a50d861b04328865905660b241a4837b07ba30fc08e88690852049a102c18519be35546a28047040a35741588d5305c20df478486590cba1b04358867f0bce0efc1a48351069e356c69d84b7054a00c416085e900b208ea2f4c1e9040603b467f42b1830a011c6a28d5502160ac416a82db00b600c469d42b1830a337c6a28047040a35740ae829f056233fc03883871dc6197435885e71df10ac6023815d040605fa0c2cd450562061468f85e91a5635546a982e10316016450d41859a8a0ac46aa8d2b1aa60b8466f84c3053e05740238bad19fe01c41bf8ee50592357432e84df03092eb60238d45056217a46aa8d5305c2337c7398d5d06fa3c2432c86c10cfe0efc1a48351069e356c69d84b7054a00c45d4c059058117a66aa8d531a5617a468f818b112916760ab8d5509860a7c302865902f60b240f4837b01c6324c5d5832f1ab2167477b45e99aaa0b8466f84c3053e057402385e91aba137c5d48cff06fe0b2432e81858d62179c07681e903092ea666f85e91aba011c73948c380523a947328eea8bd33554170837d1e12196c32c86c30d82174c33f83bf06920d441a78d5b1a7612dc152803106970b0c1828c3f1926009408e805d00c90ac66958cdf1aaa351426182b105b634ec7738d5b0696040467f80710bd235747a98d1f0cf7062c751418389be060a2f4c52703e20e1c1c6c0c10aae3c542f4434b99be34ac6aa8d4505b634ec7738d5b0392078c46342b1874e34ac66f8d551a8a130c5d68ba91e9e33fc08088c31a7612847ac8d1f03163d6c7658029053e1a9c35286c30d82194432c82b105660b241a9834b08820bec1f6867b07193d6e0c584cb1d733ae42754f599e9e33fc0228f579a8a3d56649815d065e060c26d8d5891873b9c17888c29e9f34ac66f8d4500e23b946ae8f4f1a3e3d4e0238f509e9f35540c58f4e9ea3137c75e4ee5853e3b927a7cd551e3e3a8c3068d5b0c823b9c3568d3b09423b2a7a6c15d1e97013c7a4c4e103053be606081e902fd08160ae8204872313741c846718d9219c2775c29d09423baa003c0071ab1140e01a8d5509d63be424d849f1aae356c294836d1dda0b0c28185429e8f1a1468f4f45853a0aca78fc157098a3c7a739c15d041a39ca733c15d1ccd3d0e1b4810907bd)) (q (ReplayFast.packedGroup 6 0xb7c66e459985d20b746a4459789c208422cac4d30421164e0898e528b1f13147ad458d81ee167a2c5c18b1e0916261528eec8b0f0a7c77145858ade3a622c1c5731d4116062b7858482d305540b44123821e048a157c29d055d04ce088813282fb055c0be42c9853e0b222abc5710b2915462b8859a8a7715c42cb452b8ae2164a281c56f0b0113d62b7858289d315c42cc40ed85ce03b2272c64d0bf9132e32685f487231a6c1c844c18d361a6224dc69b0cc911ee359866288ef1acc30743ed8d7e18aa1c7c6c9071d0d3e364834e87c71b2433043938daa0e4a0d7c6b1035d0efe3588600877b1ae433543bb8d7217fa1a5c6c106950e8e351847a87371a8423d43998d220fb21cbc68d07d90e4e34483ec87231a3c1f6438f8d160fb2122c63904890e3631d8244869f18dc12241af8c4a06ba005c5c700150d2e2df800a8627044c79442f788523afa169c3c51da5085e153821682e7056c0b942d18ae6163203cc11700f10b362bb852a858715d42d042c18aea169215fc5750b4d06060ae8180824b044c09241278226049a0b8c15b02e105b60ad816c82df056c0b7417f82ba05fa15ec2a505790aee15282c2856715e427a42358ae6162a118c5730b1108be2b9858684230a9c168416b82b605aa09bc115026d04d608a8134841b15cc2c74205854a0afa0c1c2a5057505ee148853a81e715d474e40c5854a3a0a026c03d0086322a003c25704a60842000c0011a8a001c01e8c928007031401040018002000c0268e671a563bbc1768f18809b324c68f804d05d634ec1768d5305aa000401d80f701e6337a026c001054e000c02282cd0726354c07c8d2b1e7a3bca000c001000601147238001054e000c02282cd0726354c026817b1a5504ee018805a809b347c09d8d1f00020a9c0018045059a0e646aa818b06f601346ae84c50996183432086ad0d7a155c23b84e882f7000c07f80451756355402d8f3d0062337c69d8c3f069e0b9c08e88e71e5221820bcc2e7118500060008d1f09c2000c0228ebc80030bac69d82ed1aa60b54000813b01e7000c0268d5d0306355426284a11eb634ac61f8027175a3ac2000cd55098a055c00082eb1a760bb46a982d519be03b432b86930c1603cc0be813b8076324a079c2a70006011400082ed1aa60bac69d82d5053a01346ae8d55098a337c340837b05a613646ac81a31925037e26281571d7205ea000c1e91e8e0bac69d82ed1aa60b540018d55098a01346ae81ef1a56060c06f81790002230c1a4834d19be356c01680771dfd037e16a82ed1aa60bac69d8d55000601346ae818303de34ac26281e9094201141028cdf005a01dc07e837b072e037c27586a90d621a0c1df8349069a03ca06fc1e90006011406f812d192607bc6958d5509422eac0bb813b187e0a4c02e8235117a01b40dc81d90aa2176c6ad86c3069a1ad429a420585aa0bb46a982eb1a76355426284a103a72eb407641839aaa131400180fb01fe337c695818b118504ae0238ebc807f0bb473a400399fe00fc001815d008e01047a48d44807f04ac001400985d639d2001ccff1a3e000c0048d5301e233fc68f8003007e0812079ceff1ab500fe02c803e80d30fb412282f70d1d00fe0048d5300d2041466f8c9300e200fc003818300923b742f386b10c1203cc01f800700923554262815702fa068c1174069807e001c024806901e707d46ae80c189ba39d2034c03f0012354c00381830092355479e805b19be00c469d829d09420b9c7914009807e001c02482ed00123cf42ee4009992600fc00380b31aba07d40ab810b000e0bb40248f3d00b6337c0118031187e01c469d812f053a02f476c85c50bc9000e67f8d1f007e001c1538d551a5601a40c581ed05aa3b5c303860d0c0a182436186410d821ac42e986870c66179c0e98d5301e60b9c1188d3b0062060c06180c1000600240a3813f077a0d2415e830500ca30fa0c1c2a70305074e67f8d1f1a5607b46aa818b1dae182435885e7007e001c05982151dd2074c0838cdf00e2083405e41d39a3e074c695422f817e35620e9c1ed11a501a60348d5319fe001c1538d551a5603cc0958d1f02ae13140c581ed1daa183432086870d5a3a942758d3b09360bac1d18349077e060e1bd8381042e3572095c15d1e96001a076c0291dd501a667f800700920bb4034810b1e7e337c0758f2e817f136473a40699aaa001c0598d5d09820bb403480491a563d6c7238d1e81670bb403ec2a70721001e003807d1aa63bcc0598cff1aaa001c0748bab005a01dc05f849f093a12846ad8d571a760db415280a70626394a05fc0b319fe01dc0228d551a8a01f46a982e10306001c07484c3053e02fc0c58d2b07763bec16440bf898608bc7448eca816701f46a980f1000d01f66aa8d4500fa0b6c69d8031054a0b5405f800701d22eac2f4805b19fe005c0758cdf06d23a2c15e83e3014e074c212812a80fb03b467f85e91a7602cc66f80690306055c0038d551a8a130c14f8c3f1926017403e86c30d4e139a03ec0290ca2170c159807d001503b60598cdf01d6001a059c02d000e03a405f80b319fe01dc7808d5b1aaa3514261829f047607a41038d5d0a4e03b478982c881db001c07480bf016633fc5d58045047607fc2f48d3b187e009c6a28d55098601a414f837b1c9204ec22883dd175a) (q (ReplayFast.packedGroup 6 0x4340324073812601e2034c0270bf9017e02f803d80d2322401e800b11d603c464a80bd016a050c57f405f801601d401e806900020c9467e8d1d025e017c03980f11a8e02f61f0836d13b901ce43c88af026a05dc14788ca80bf01cc02f888b142e02d44d840739116285c05b8a00807b00f40058001017a0684648807305e6133c2e140bd8c0a1804024813a807b00f405e804709d902f601e80470b2e002c000813b0be9022601884ad040900f625e803c80e3037c000403d80ea0004034800b00e20224303803d0bea04bc19d83251a9203bc1b683df1e860c4c05e415187f611c2077c5f507b60da4189859b021a03ac4334089811203bc0c5817881df00f40f6803d01de04bc443805f10dd04c626284cd1a91022668e82df1a4501c600080710bfe32540d082dd1921021e26884ee80e301d400080df0b3101b616480678cba39e41e0405f851e04d201cc1b700f1002e07480690002002c036810702160ef403a803916f22ddc6178c8f1912321c6468c9100be16fc64b405f80820474038830b004e17cc2fe8383070a194c32a85d50776177c03280670112021c18f805f04ce0d4c0de83990c7e0a5409881508073000403a8039064a30f201cc00100d2002c036810701d20ef403a859d053a176401c805d004e0c2c1928cdd021a01c403285d10baa0d2c32984791d5516761928d38877b0ef430081a100e50ef603a83bd064a34e461e810d004e0c2c02e812f00ca175c1df833b02a50ef667e82d719f501b60058069000201b41de8c2f191e322464a859d192201041bf85a70be7009c26185fd1e060b2224fc37108020c5a1dec001093e0ef22eec3fb08d9163602385a4877b01d4000800b00da163401683251a72352461e83270be6009c2fe8653077a0cfa2c6c00100d2002c03a85d90b1a176e1928d468b1b0c9469c8d49187a337401385fd1cda16322ecc32519f916861de86528b3f07b40c58a008b1f12842c7406d8b3e01242ca860d1a7a0b946af400b8062002c0368c2f0b42041c0858ee7190e323464e81e3023a07244b08313024e10cc15e45a180d201b40058001192a16842d3cc97034232442df80008b433224074859d192201041bf84c30592197473c845f078116766448217193e0e04597406d80da12f6000849f8342037e28d82b080db002c018800100ea01b4083810b1dce0c9406f411f826e0fe408f40df83c630f46948cdd1a9e17cc2d081c9024e10cc560406d80ea002c034800100da041406f85c506da0c9467e810d025e24621b6c451026d043661e811d19b9037e000800b00620c9461e832701be17cc09384331651037e61e832719ba04744c4406d800201d406f804700d9037e0188069021a079c000807500160c9467e8d491a5234746a7803903da062c24f80de864f117c6a342b186520c946a641e786da393a03ac0491ced002e0188001001612b47968075185e068464882dd192a041c0858ee7190e0c4c0f18c8d193a04740e48964834301242ca407580a2002c7888074823f04d409b825104a60fec03c8e7c80eb002c2ca8031095a3cb4102842b054a03a403480010a360684083810b1dce0f4c17981e30a3e12f424684d1063608541fd8301026e008403781e700ea047c67c8d291a6a346c69980390561079e0978d03064633f20d0c00b0b2a1772005c069000206840248047001618120d0c0e900d200040d08c970bfe1814644810702163b9c2cb8c87191a327433d8c8a834301a40008e77001616940bc82df0b4d05e61928d4882430c0403040bd85be30f466e811d123d01d619d89b4807b340416f8cfc801716640858607020e03a403a829f05be00f46808c431a46338c0f68071025e01740128157017a079c005411f939e08744e5407581d233f42cc8d490c0e34740838ee719ba19ec6a7406980d2000402285950bb501ce64882d7191d01a60bc8031001e0114000860f0c4a18ac07080e5051e1674034406d864a0ca42d28d4c80d304b40168031004600040348c2f191e321c1858e4107de0fec08e8127062e261a034c32506420c9c6a48ba5174e30f469c8cdd1a3a017414e85fd02ae00ec3278653069617642ea807500e63a4c0368121023e067c0d080688c5701540bc460f808a183a312c0451ced183e73b85f58bea35241728d388c1b0ba41718d3e82f3011473b81790002016c07f8c8d064a34a2305c66d0d55182626c82108c0f34b416f8d288c0b325c16f8c908c03325c1728c8e8bff32541748c968bfb0c2c75345f585be0b5c69f45f3860a0c2c1868d391a96179e259820482f3011473b8ee100b603ec2ee80010bb605e22f1c52308e5168610c81e319ba30f42d08d4e8b7f146c2e141799cee00040bc859d8b4a16fa0bcc0010bce05e41928c8b192e30bc643818b023a178a0bcc5e70b3a0c4c0938433057a0c946458c95192e321c64784cd031605e22f3cd1d1a92351c66e8c3d0316117c08e85e59432178e2e289288bbb00042cc85db8a3616fe2e185be8ba70a3c2e3c4511c81171621481268b870c941918c9a8b7f32442d3c3291a9916662cc8d4705be357a2d2c4db1d79168608e81c912c1167e2cf8d4705ae34f22cfc2e305ba34e22cec59d19c231046908d5f1a8e04740c582df1251167622f8599143226242ce818b19c60474621459d99b2047461b459b99c6) (ReplayFast.packedGroup 6 0xe164ee8385160204fc30c45b7884e113c2db84708c33109c2dd84730212262c307c2771c7506a6035851103510e165808219146a0e145998a5d085227741408ac31436058c7438b350b5e0a6432286290b8a01ec04c81d10a662cb21c2c38513b9183622683cd08d9182e2888e450aa1137e26f81808c0f14cc0e740bb88960a342aa80ba8c0b064c0bb81a68b1f163c3654603837618d2300c3ed039917fe04b81248bfb12d40b745f384da080429984cb0da2169a05dc0bb0aa238fc09945e58c6a18440cc45df809605fa2edc4b502d917662fd86208baf05dc0d245d58382048a2e8c4251d0d172603d81248b8718642e681228b7f064c0cd45a789f610742c0459f84ee39aa2cec41d0b09166e13b81288b3314cc18e459580f60d622c7c67306b5155e141853a89d7089c75644dd84d614cc28144db884a11b2267c3fb063512f603d81d0895b0c5c2598f2c8937397428144798532395c27a41e783ce0c421edc2fb06210f062dc8472863b09ac18e8502877f12dc10243bd89b606021ddc38516010e461a28078871b19d42e781d0870b04fc4c543838b7611ca1c0cb31028e2c021bfc44900d604ca1bec4f709e907de0bb81f6866b0bec19a43698bba0c6a1b2c6cf06c71304232435388a239421a5cecd03310bae2b88555035a0baa193c51109d10c7673081ce8147028c71d431987221b72179c67306ad0bae76185508593111c163855507560d041c442b18aaa14ea14ac3f906dd081e0d686348403099c20b8063010a048a0ffce5f0a7507d626e82ce83cf126c36741db897205b20ecccc9025e344a0e9c36f006a179a0d0c4fb190505e6257816c82eb10a4760417181f639220b4c4af02a700bc0b7413b869e18740d441318c6a18440cd410d806612e40ed817081fb19e41c440f9897600dc15d40f1806a079a077c2ff056503b61ad80eb8ce60e5a038c02b05b601c40b440df87de0e7a062c47d1ce9030e0648078811312bc0b740718c061a9c765406587f211b202ecec30aad013625d816e804b334c70b80df018633d466980eb1c4a385c64080f7023a117c1928dfd009a01c468b8025025e175c1df8152809b334c0778e17190203ac71280c319ea03dc08e845f064a37f40228071004a175c73c85e5009a03fc6d9818b078238b41bd8594809b21842e288e8804b030c67a8c81004a334c02e811d1c2e03bc02680651bb60c1401880c501120af46b58e2d0626062449440eb99a603ac17680fc81d703bc0618cf51c2e32040788db3021603b471680f901d6345c77085e9005e376c0378d6b0616062450a40f999ea320408e888b10c206240928d6b04e603d6017816a81e3030c67a80f51c2e03bc66980ed1c5a062c3c0888b0efe014402a8101023e3c9468b40ef9c2e0b540778e2505d20b747168f411bf903be0618cf501de0b5416f82e51bfa376c02480311dce17a402d8e371a2e03a4085867b1b65030e01680c31c4a041c0788dfd00920bb402d40f181f2334a061ccd3005a030c68b80fb01e203f66fe80f9864a385a078c045074e016c038ce1719a60b5417582ef1c5a01c406f40c39c2e030c077ce2d01db334c1928dfd00923cc2061ccd3074e0ba406183251bf9030e66980c301bf364c2c683291c65030e02480c305d601c2061c17501623cf46d982150b3d02f604b8273086638ea038ce171bb6389403884a1098a13ac3538e6900d23202038c189031635ac6d9802f01da33d40ea816a80df0c641f9831c80cf0a3c109403d86ca0d8a01dc4a10075002e005858d007a000403385c3192101b630b838c807b000400580470b4a00f41584067801600f60238e6e80470c24753400b804600f4000800b05de16fc648404d805201741858200807b002c01182ef00e1008e0058001004601340338c8b192e325409882f1191e128416a803c80cf0134011800b0002019c06f832505aa34e46a484a1026200ec61e406785e2176a026c0230186322c64b8c910262013400582d50002117c0338c8901e20dfc0364067808a000422f800b05aa170c07c8c8d01fe30bc03380f7190e03f41038c9f1e12146475480bd1931019e0378c9f1e120df4033406f840e135c07e80e51cfe321c0378c9d004a04741a880ee81f3002c0c580f91e4d030e01180010186037e1928d1c8187008c000813102f2002c16a8001074e0c9419382b1187a14646a5830d093a139c305833e817b1a9402f40a584963b0202fc49d09cd008e00080490046017c645402380160bac16a80010046325c64784c5094200f6617803b975a01a2011c00b00920bb400080df00460ca473884d91ac1008e00582eb00920bb416a8001004602f4052803d00760ca473884dd09b2340c6b78c4701e204bc0fa838100d23c8406140a580920a9c086802d01fa01dc72481ff1c8239c41fc83ef07f61234010806104963b040528e9f03b20dba086c049065200f473884c5094213640e98ce481db117c07b80ec8047002c175804900460002077c5c9078503b678e80ec81bf000400582d505d6012401d8329007a39c426e84d91ade350c2c78d30817b016400540938526115c720405f865239c426c8d26807b0ca473884d91acd008e1948e7109b2350a005c03d00be011c276805f008e165c005800100b6008c018802d064a352469c8c3d00d20c2c02e86530baa)))) (q (q (ReplayFast.packedGroup 6 0xed45a54a1988720e2250bc495091615a2500c495090615224eec283050227aa4e0c9a1027a2412360c0630d8126c60c981a6935b00dc2ed806e835f06b43fc415f885e06ba057c293022615d413b815f015d262622982be930f061c000496199ce33a40c48cda9253328c6468189195d24660b18a6e91d3058c51548e7821e044448e40958866025409348cb9c960ac2461c265043613740ddce571d5901b608781bb00da048a457c227163915461438550839f097c0e7488b84ca13d21c0c08307011fe60c98267069d16061358580891f122424741c38c260d3c0e18198838b07145694207850a081a3b5c1ad0485158658e856115e91b563b58af4863b14cc20c80830639154622185508c031b5441e45f18ff22b522b0c21b15a5134e13e828315ed090e3008244838b2c741148904837b0a442b0419789a61262036c1c5037a01b40cb41bb84ce06ea0e0c1c1032d06ee2f585f10c6a185c12181bb032d181e042860690f31084042859890c311f42a247f9957216bc56b47e187f639023c0caf50eff2d8c3b5c55516b11d262b38db68e1b1b2401781dc895712bc25581e28dd716bc53946d58fea16bc42146c983ba1b0c0b7419d9d9a06722a8c5550aa1036606c80d5004113ce2158e84886b1b245b040af886a044c2cf80af09e603ca364cb630b5e2c72361c1dd09720782360c26f03361afe76685808c17111c305420d8862142410646bd8326065a35cc289051627aa0f5c1eb1ea2084a077c51301dd1a6e20183f506e107be34d81ef141902be2b9868701e6115c26b80ae8d671acc58e41ef8d722bd20f5c1b1041d067e36286d3056101760f5828503de067c02e46b9844a241235bc04501c9137e27b831a87430eb472c404b89be1a140bf804b074107e605b855503f1036e06d81368d6b099428145618ac216a2359c905045a28aa077c50101dd02be72d80ae85a314241684327888e0c9a358c6cd01451a460b086908d5b08843f0437d8d8e0df2355c30f1b39032e1f784ce8007032c00146a5832606621a1c3c906862af2351ca2b04422bd2350c18914551a7e5ac83ad169d1a6e57a822312091a6615a806e859b09fc14089c0836b06d41664693883a10844c846918366008231dc55f0c751a3613f827d15051a26240847d0ad1011e023817e8c9b115c14985a88c77156c24c463989ca1a0a026c273009914be297869e80cf06c403344a984e638ea038c4a900e1169e25b864c8b0f12fc02f438584d618ea0d7c343070905660ac81ae85630a1c15841d78972075a26ec41909b905c60228170814709bc2d3404d885e028a020c0410b0d00de01b804c8b2f10d431c404f809e165a0b9c03702e50ac622182b088d71094235464d830610cc326468788ae0a4c160468385f6105c1cc467b9c8207fa0fdc4331d8107e60fd823f03f1199609f8b068c7b05340a388548bfb050442f45358d6e14d21b3c8370e8205043b642ef805e17f208bc11717f104661b38548822f2e3408b81190cca2ef41948325183e2fac15384d9009239d41778c1500ae00840ad8bb10c7a062434346658b1a0ca460f463f87ae0f34165463d80aa016433d8e748b431684755440982822742202ca0d126204fc4da43ff884209c427a40538a320ffc1fb85210a3e014c5fa847117062ff42028bb702ba011c7a686831d7a2f945e7848b05b61022202c1a3065e2f9415380490812199416a80011cea0624344867a80a714641ff85210a3e0fdc238805305aa18f420280490c7e2e2416f8b7e880b00c433d8e75080a18fe194832517dd18f631e832917120b945bd463d98320b945ed4409822e046408a81ff00ae016431e802080a7045420481ff00a60164341863d8226045431e872b0dc2053c39e44098812045c08983f70232045418b81ff00a6015c02c863f004218f439a83390e7918f631e868b8df604f43a9463d829218f231fc1150d161a340a4863e880b10241ff83f7080a2e0c5c7832316fd1a3e1a688288ccb00bc332468d8d1604543ab81410ff11a2e08981150e3a1cfc0a3872e8c77020c31d46898226045402a89ad124204f44414687822604543a486eb027a1c7a341c11702320a9401880208d031c3439f813d0ed519fe529893b028226e233dc11702323c6a336c4870a1519ae56c85af15b5199608b811902de056c24180208b0710b413a858283af075c0b646638a02141c24c44b3896612c41b7466181ae036c0104315854a0aa418a453d8a0a13fc24c45398a7214f424c465f851e115406e81388cbb10e421e8b1a8cb7122423e85488cb30a3c06681348caf115406781368ca7115406781388ca30a3c06c81348c9b03c471d464188020fec1cf438587920e1231fc70d028e1ba231ec6e5028e1c2a0ffc9dd1602050c0ff88ea8c77106429985811d6a0e0231cc27704690e061a083ad06b507fe4ee81ff0701167e21a859e8c1f10d4307463784c216fa30cc4350c3118ce04c83128bff09cc2ff458588220d942c241ff83fe2c021ddc341072507fe4ee83bb03fe2cd4315c4291d0d0e1604c837083ff10a40ff860d165d07fe4ee838503fe2cb404c85c483ff112c14081ff0a9a155457581750b8a092412380fb042507fe3128ac303fe398c59941ff8b5e10640ff84dc870b27741c283bb0c4b10a472a46218db214ea30cc0970c1d) (q (ReplayFast.packedGroup 6 0x396a059c08300fe24b2044c9f912460204442407786e20efc1b9406980d201dc04482e91a1604bc65b40899a1204bc65a407785ba0b7c0ec406980d204bc6608cbf05c232ca034cd111a0e0b84687405f884611b201fc63d080900ae3b3806b0f7900a60158f44804f15545194005806e05a40ab84bb011203140028bcd17d22fb45b680270612093c1fe825507ea3b0419f8e410811008e1948b80800b00140118be916e2017c034802917d2302c0ad85770af20a9c61084d9093212e4611834d007e055c25d830b167101a615385790aee056c5ec8bdd096a136424c405f8976017c1a38bd880bf031425f81570942139c3538e6900d22e2a01fc3f508061a6c086836e805300bc06283fd04aa0bb477087868047001425d8347182d00161538157097603142bc857707ea100c0ad800500462f5c60d830909b2126425c8c1d005230241b7834d18120ff41fa846d08be2cda014c3fd04aa00fa011c0c507fa09540118bdd007e056c2bb8579054e136424c84b917be1274024802f018a096c20383f508062f541b7858d176a131427386a91cf200a45e2818b0b162e7402f80771cf9017e5e2824f04b22e4c36181c90ef500a60ab80c503aa2e4c22f835101ee0f0a011c157009200bc25d825507ea0964201815b0612008c34284e1097200a41b785a5184a075c606402980920bb4059805b1dc2042c109402382ae0c2401784bb018a008c5df8029181a2dcc013845f067d00a602482ed142a016c0c5810b1791008e0ab8309093a0a9c25d80c50af215dc1fe825502b6136424c84b9004600a401fc2ed0cf500a65e083f50ae6100c1b78bbb069a2cec28e857d1785008e25d84c50046062c50f402382b615dc2bc82a709b2126425c8157018a008c5d68ea680470314014802700462eb406282af069200fc1a68b74807f2f1c0ea8b96804701241768f3f16d500160ab815308fa0b3c002832916f900160628153097200fc25f82ed00be03140ab8005004639a40348b748047065c251400582ae0c2425f849d018a303c00282af1cd2017a002c309053a12fc24e84f1018a161c3538e6909fa0014011405f8d4e017a01fc02f02de012423e84b9007e30740ab8bd7061212ec1fa840318120dbc0ebc34d1671065e73486ae82af02245f3819717ee12ec062824f04b22dbc1a38bfb02ae300c08681d70e1a076a0abcbd10ae60c3c5a28bd109422da473486a70b0e2ffc2be851d180d02265088b6f09762f94508808917ee0d1c5fd84c3018a12845d68b68811312ec1a384af14222f9425d80c50af215dc0ad8bfb0a362ffc26384f10112126426884d5180a2ee45b78157094a0a7c2ba830f16d2193c75485c1099a153c5a3408980260222508cb910a3628425f5c309103d2e2e25d834716e12846508832517162f94062803a97d312ec1a3403b898600ea5c8c323064a2e421a3c5790ae60d1a5f2cbd1064a2df20eac24f07ea07540828ec101512da60138bea94230c945b4432b86560e4a29ac0e70a691abe35385868a6b284c50685ad142112ee20383f5062d031606284bb006e14d428d86af05ae2e1e5c3832f17fd1abe5be832f17b914d65f28534897703140a984af09762f945f4453597ae0b5c5fb452f8a4e14d2062c2d5009203140a9419782b612bc0cb44e18af215dc15384e089fb1abc29784fc97df0bec22080ea832f15e42bb82a7032d2fae1878eaa923b24740a1813d12fd24764eb8149123927062fe89c113cd2f965f282df05ca2f325f2cbe705b62f422d0c47d0ac5128e251834d06120aba19fc309094a168419f45578b62155a3c3c13903fd0de6022802d06f11df60ca81a30f1d0b161628ded1b820b8c6f9477b86a227e2162c2c51ba60b5c70542c5858a0b745f246ad8f0e1ab43fa47798ef61df410d8778899b133475d4be59b960b646f64bdb8a1216d41174bcf84360a625dec1630001163e26e85330b1d1a4e1468132868b098c1a2432788261a4a175c28b064d0a1e14382ea976f0a1c5404bb197621c740a586e8976305040a286e2950f0a0c13f827d150d1b960a786e496ef051c5bb41e183c2091c109434584da0d12061c08d018512de0a689d8857712dc15d44e189c212625d7c64505312eae128824703bd0d161388a5680e70d1403943a585561254245856507492ea6208840f16050d1e25a850a81870d1c0614ba789623bc42854035806a078a5d2c555162d2e3e131826112892d365a688db07622c325a6c3b50752237247dcb8f11f60ec45a64b8f876a0ea44804b8d882a1044207898e97131044207881097072d741d48b548a830dc41b98541040906ce1028011093101ce0d9807293eb0a244fa40c38366030a336c47d0cd92b0648b89af8282051c4c0491793b2053448f491184ae092c38643b995820ec41dc8b2e896712cc285463d8c7a051c0a689108d571aac6d3463d8c7a26ba3acc759067a1d6a204c917081225ea48bc147029a246a31ec141124d17f631e85fd0c7a21dc0a589168c7b053c31e45fd828a17f24e7c9d9139e26da5bfc26304c209944a348ff943623fc1d488f895ff2bfc58b40798366023403c47af84c209943d74b7b867a16125bcc48908fa150a5bbc1450df50ece58883b31601273e11089ce83ef0a140fb4b29882610442078b3a95ff0ea45884ac191fe0ebc4754a1b8762) (ReplayFast.packedGroup 6 0x16002848b092a004c08981290052072c1e681d908521894500856300360d4c22881d5022e396c0b28c288037004c09488290052055c0ff81cb000a0f3400982a7054a20d40f2881f00360962014c83b00520aa4400402985aa00a4002816f109e0bac3e04029800a05bc101843b002604a40f28b890dba13040cb80f708c9004e40080290b560b5441d80130e8a096c09f81d50ee1004e0e58005079a004c0214029859e2004002829b1076075c0b785b90ba200a40208cc683af0a6c41d81cb000a0f344278835053620ec0e58005079a122c24a856300260b3c40082a70e8a04fc3b8880d06a60b1c08b81d70f81055e0ab800483af14446ff415787ae072a094c04d000a120c24a812903be075a053c4430ae20d0420784650d2a1b4c33b853b0a560e24120832a8087113c053404180260a9c6f6803b865e3872011c44f05850016021804103960bd401183310009008e00981cb0076008c0ab433183ca004c24884830a4a398c28540a7857e0b0c1488a16800b072c00280a6849b0fd41fe84708077045408980a6800b004c0798483054e12541e8845103aa150c23884290076001471c8e030646387a0e3c3a90629065e41483a9106905be009864d08ae071a0b2c8490fae14cc414402380462e445c3402380260a9c5f8802317cd045e3f4884f0aaa20d2009c013069a20ec0ec8348818b10641a080830b1d01c6147813880270d3441d80130a32065a01dc25b1001004e400834900260daa014c1ff066e1cdc09f875e80370cdc4064013869a20ec2dc84830036004c15285190a361694126816f00520cc401d830d061231846258189187500ee009848302de006c2d2851b069a20ec0e582a7054a1e7401d85f510120f2c005403b869a0a9c1528165032a01c40c48c4b00763132038c34d054e0a946308c6700770b5c19f40298026120c0b7834d107616e412681cb054e0a9408b80c5084601c41b78737074600ec6ea8c791bea0b5c0a4802907ae1c1201dc2a7054a06246bf8d8118a20b5c01d43a3854e0a942fa8d651a82352c01d8c4486df0dbc1d181891a820c2c62243a39baa0c2c63c436f9afe0c2c62840718026120c0b782a7054a1e0c39087850f1a1ddc2f9806318f2318c622807118d10dae1a6883b0906006c00985b70a32146c2d2816f00020dac6c38e0d18de06243c1872100c61dda1b5c013090605bc00082a506620d540ca879d061e35f40c48dc486ab313c0c48c6c86631e0c3c684fb0eed0b5616a8330869b0b541a4c4910916145a155cda51b3a0b6c6d141d7854a0aac04c81d6866320042d8884e849b109c198824d1cd50abe2cb836b0c1d029e15780a70e390cc621380c4862f0b1c19842d59002024c154c1470ee10a6e400814d0e89071e72881c684b30b1c1568db8849f14242cf4203854e1154067865f0749079615482a508660c5a0efc2770a89075e2178376839305dc6c541c7891612542b4856502ab0a4c32941098866049a01ec2650935007e1358e5d09b90016002801f074e108c216842b07ea0fdc154803d0922120c0aa8109038e04742858c830392052c37884fb0e2d072642084fb0f51071e39f87470e4a068621d817d86721612084c1550922120c08487470a161c9427d8cf6821305540d0814b021230d20aac8190e6e052c382401f803e0012053c2af0eae0524374401f82aa1d1400f8013014e05f4389814b107506863d4881900c630d20bec2a519de12442418427084a33cc2858beb19ed0556248848302aa04740be83550e121e840a58825084e1094285882d034220420bec155023a0a9463241558922120c152873b0dc61c941aa872f029e1cfc21384250e8e142c39b84fb1bb9042603186f080531ccc40480630f3100160028e5b021200a4089811508e2075a084c2a517c2044c08a82ab03960dbc608834d0ec61cec0a088248053001472d8107054a2f84089811505562e641bb83550e761fcc09f8762800b09641278005077e00a40aa8109000a2ecc1528be305562e6c1bb81c8821300145d981091796071c3eb415583ca04240ef4029877e00a41a4815508e20f720aac3bf07860f2c020c83b0e26053c4004029877e20a41528be3000a2ecc25385750916125402081b900860b541e380290ac619542978c2c8087006c009805a80831f5c0028bb302aa0a945f184a7054e2fcc2ba849109160a6c00f801b092a071c5e583c305aa0f1c01485630c9e3a046168e4d1d521324293804107462e7c072820303d22f0c021817d0a1e145c61343c3901a0a9c5f982a517c60b5c60343bf854a2f8c155836f0d1e304a1b9c0d307390d4636384dc868f10f42ab43159d221192173c4cb0d05096e42785af1091072e12d842903960b3e02c88010e8a052438942af855e1bfc09e872e855f050c09f86e284b73afc3b881cb00b220040a1871283ab109c2b982a90556075212ac255065e0c8c65342559b120c9465541d9822610a406241d5822a07620e5c80d03aa0a9c0e5825505b20b9c1718de484ab0a9c15282551b7a0ba46dc425585c20b746e241d988a2102a0ebcbb10d01075615382a5039607546dd8def05ca378a0eac1d51b860b6c70241d585be0b5c6e641cb85aa122c24184ee83930d540e587cc832f109418a415788d2119c72d410d8bde19cc1ac40f78672207a062c575089e))) (q (ReplayFast.packedGroup 6 0x5343918731067612ba1a4c1290012398c3de814d0e4d097609480091cc6124c246825d06ce024c28b88430a220f0c261425d8252002473184f704ba0d241aa84af029a1c8a1aac339029a1cd21a4c493091a145c04983668253002473184f702ba056c3db87950fea04a41a487ef092a0ce400084af0a360d521a4ce6304bb10c40658e6b048e39041b341298fea1e543db8e630a3a12bc19d87ed00b20daa004c4f70012147409487b70f2a097425782f10fea0cec3f680590d320cc41b542f180de12140088019069a3acc17883d300b505c622f8000825305c43d780090a3a16ac0558129073e11d40498e4107fa0d2414786df07461a7223ac49d09361d9a1cfc4f7090a004402c86331e5a01bc23a8147073e1d2c2418759095d0e7e7208137048e03ec09241298e820dac2038367029a196413f80930d5a04a21a4c39f0692053c17586f2873f210c0a78718815700641cf81750b8a10a4139846d01563cfa0b8c0090b5613dc06584a7073e114422681750b8a122c1398219043a05c419f44a789ee032c23a87ab028e05340a78741094e1dcc27d875a894f0fbc7608273024e056c22a80e5001603ec253425d897e1e52004c009096a097225fc80309f61fba25ac4b5073e1e5440184fb0fde17441ba44b588523a1c1ba4475907a11d43d2449b89362ddc0a1870a88eb13ec40a446b84ba0bb6008801908e60f341e5805a801313dc0ad84b50986146c23a8001194200241928d508013056c2358001091a006473a800905da01bc23984bf1ac511d60ae847500de002426284c7064a36340c48e10898f333c0c48cac898b37ec0c48d82898713dc0ad8d711c3a335c6428195061a1e6c192806f0012380225ac15d098612d46638c750efa363225ac4f702b60ca461984b5061a1e6c191806f001232f2261c15b00020ca465044bf88be205225dc27303f512e670c8e350652335225accd5032a3282257c15d02b600042578195186231c40d18c4e895f384c6c381a31985129e0b186f6894b1c7c39481630e45128e03587b689431ff41e1c3c3106d02ae008801d0a960f5c055449d96ee1b9224dc75316ee1fd2004c48d0011120e3a781470f7911d624181891c2231f423a8e2e89070574241449982ba056c6d88d7b031234da24ac7950e56018c3f744918e96051c3d2448b8f5e16e41fe82990c8a1b1c422881b0b3a1eaa241cd951b1a314c23ac195061a1e6a1a5c26f0b3a13ec1a5446b800231241868d6c8747088411686f88417082c300437587ee1ff21b2c41306ca1372195c34d0a4211ca17ac42308a20f4c236425d86560bd43fa420b8746201c2d68802806700dc01983748413082c104825c873303a411e435b883602141ad42a9883a0bec1cc40e5826e04d41f782a8801b003c00680e483ab02140ea4469941e24cc09f89b6854b0ea4152421d843a1de2159c5b50565119e22586928387099c0e1406d84da01b202ec1a300b90a1e221828684e309c430344578516182a205c5b505a1102614089f4880f1c9c3db814d073e1ef2201c5551b2d04a6131814d053204a432143c7878e100c38d81430dc10f1e345872a86d70f1c1b586fa839f086c0d681ce86930bac3de421d843a1f1c11087c482c305840ad8f328233109c24284970a120d240378119045d0ff6141827f0f850e7e1cf840687ef0ff4425439f88120fdc1e6844d091a125c2058353019e15941cf83f11d7d102e201874088131d041fb815508050fde3a0813f0eda0fdc203848d092e0d4c2b48404880f1c3c0a48740880b16e434343f78e820fdc20281490e1d10161a98403827e1db21fbc3f70fca08843c443f790960ff41fb883105621f921fbc3f707fb16bc42243f78dbe192c141874104c60a621fac6ed02921c8a14ac05f08460a521e3c36b0dc20534385431d835a0c72094c7bd0252210a1e1c5b110950efe2188bda874b10f427443a38b6616c442842f585ea20da05dc51100d602ea1c3c19308e90dbe1c3820086d70dac0a7814b0e550dae39e81490fe90da61758e3d1d590d3621283688693109c2358509099d087610e82270fb50cfe246815d092e058410782150522158a198c011003a10cc2c9432b8ffa0bd62d98844856713fc17a82bf07de0fec735824b05650bd612382531cd60fcc159425984b239ea161c55d0585005600a800d05e90c7e2b78419071d0c3e228829a85eb1144001813685ab15742ac8048859f15c418f8323071e1b5c29542c388a60b0a157ce410553091c76042a780de05cc00042a5868210e41c5429b884a11c20d9ce7b046d001600281b284b7001434840d9800a0362001c00500050966002863a84270014330409d800a0272101c0050a790796002866283bf001429c40a1800a028208fc005023d076600285368093001424c4021800a0082004c0490011075e2dd82af070507561a081cb8832163a0cbc031057905be7a8821302fd059609486c482af07d41ce41298da60baa08bc7f90c89004e009867f128604fc4dd40b38bea0002044c0b3011103de07b811714460ec45104117876a0eb451340f7911e224c1d4889080532d340144043968e16c458440418082010c635830918bd010e186830f1b8501067038c770616373a014cb0f162a0eb446f401b8812277c33289908027004c0a081471275004e489814d1371) (q (ReplayFast.packedGroup 6 0xfc40c180c108a2394403e81e5109a00141764297853a0a8c26e85331d6d033e10e818300fa0bda060c183104e079440580c103ca0a5a060c65705e500160028ed1019e03041ce41838306209c0f2820308520a5c30681ff05e70eac419429790160edc388420384b21dba0c1c827082e21342b8807d053a0a8c150876f0222112c1c9866f0d8a0d6403d82590852060c42385af09ba12a43ea41d78b7611ba0c1c11103ca0a7415182a10b7609dc2cb852d0b4e0d5c5e9866f08920e4a081c57d06ad01f60eb884d0c561d0c10183d30b72113c179830503ca0a7414f832f1e0e3944202807d02061a240c18dc1052e366a197c13f0edd080e0f282f307be108c743407d80fa101207ec20301f90bce0eb82f3109a18ac3a142f3879a0bca0ebc1d7079a0f14413844d043a10a420b82831d9e0cbc23885ab0e221dbc42387ad0cbe09942ce87e70da2088c34e432f8ae20a8c15081110896050c1c987150dde1b142d7859c83af15c41d381e5053a0a8c15088330886075c1ef8827082e0bb41a9876f022204fc1c987430cde18941ab83590faa01ec299860f108d0bb64138833088615c414e82a3053e0a843f38555071219e4338838f06b2043c03d85c50e85075e14183d30e2205243a182ed009a075c4238a350f5a16bc72e859c85e30f4c41341e583ca1ffc31583c107ae0876179874283cb0cbc10e84510a961ffc0f2829d05460a84423884d0f7e209c2d7844705d6106436b86710d8e0c7c26e810f0faa0bc43a18273074e10a42ca8e3a865f002410e42f382921c42178c76f05ee1d0a176c22d0f150b56175844706310b163388358856b11442148470843b1dbc0f2c21d08e616ec0f281430ffd0976214846c83cb1ffc10e8473089216ac423856f043a044415182a10e2207941c986c50d6a14b412e882709ba1f54312825884bb017c1fc8abd04b304fc3a141e5908e108420e84190e8620740f28826843b0f5c38883a7053a0a8c10e86710286096412e82b50e5a106c0408358856b050c08d8e630e5909761e8882684b30f2c1e8821d106611140a1882702220a8c150831f100908761e584490cf20e9c10e883284ab0bcc1cb421d85460a7c05a838a84270d741f38360841710d410585b30b622d9a105c435164616b4592420385420a8c1c741e5856a0f542158099093d077e0ef821f04462aea0efc8c704362382052c0a500c107665698b4f0a662d8206cc0d9027100560d68598800b001400a4181800a09620b0c00505a9036600280d880070014001415d800a084a04ec0050139056e0028202825300140f2411f800a077a050c00501410466002811e816700142c440ab800a0762024c00500910086002802080770a440c0402b884a11b41fd8633095a0d3200ec125024e091c1f7813880330a2c2b5401188521832004c4511d9d00163c480050f2a002402c86ed07ea053c0a187a50e963abc0ba4009800a1e5c3c78795001200743a5806b0022330c248833705e21e6a008c019002200143c7801d0e9601ac0ae8009091a39d4015805b02ee1e4c3ca852109220bb42398ee102160cfa015cca9194a146412a401d8022006402d80050f1e024c3d885110926123428b815d092e196432b87930f4615b40bb8402800b124c246848502ba004400c815b003a00ac290851f0a3203cc05980050416142c0558e7500b6195c00584c7098a0c9401d40ab80b20dac19884331d360fec1574005803a00ac059851f0a42124c24684850032125c731850901560dac32c865700b239c40028119058a041c085849902c2087208cc15d015600ac0ad801d1cc602cc28f852106d6195c005848d003239c426280590cb214643dc87dd02ee0952055c02b003a02cc2908519015502ce2908493090a0c3c2288471084e142a015c01d012600ac0048493091a057428b8d91005600240ae8d87065232a2015c01d0012124c246801902b600ac0498517016600047098189065e383435d8de6816700240158493091a0074049851706920ca40c48c7f1c56148c25c846306ea167c09481190e7a018c40a402b803a0024249848d02b600ac64c80930312145c6658523097204a425040ab81e61282015c009092612340ad8c990126062428b8ccb0a460dd425c401d8012123400c815b0166007412e802b198632640c48ccb0a46146c25c8cd108d60c8c7388cb88057097400e80b30eda128c0048493091a056c0a3813f00561d0417884291d0e145c1fb84b90156122c22681870015097600e80b30eda00240ae815b1a4a32a40b1806b0f6e101c12e87b48693056c64c83291ad1007624284930166142c3b68011003200741a48433021207ec139835506ce0cac0838f3f07a2164a1b3c76d028e056c24d802b0fa20414113816319190d563b680b306921214249850b03f609cc290815b0f6e1f1c035816319420004005846305da1fd21a4c741027e1ff2059c76d091a1214008815b1cc60d9c1e3838307a60f5c31f84ef1e5a07fc0598163020e042c0b084a5027e1f1a08cc51b0a3e148c16880cb048e09d415f8119094109762ff827302ea11d2094c48d090a125c1c1842709de39ac11783d104ea1522004c00909ee124c2468485092e04a42dd8383084e16dc735822f0a2e09d42a4852507a23b6a094c0091cc613dc094834904ba14741b58059106e) (ReplayFast.packedGroup 6 0x103c476434985d62c9219fc081156d05761308eac824b04940a3814f10fa04940a7815d1cc6197c19f809f03be242c47888a5014a22e219fc5b3066b398c485415d824a053c068c14d10d1029613280a4813f115404f80e501a20572199c26d021e06b41b74315862a0baa092c1250cbe0cc6470832f828a276213bc14501262762092c8e104ee05144ec80931649027e139809f02490abe0a5829f9cc6260213bc8e102962c242c884591302398c10582770dae1b1c591859d14a909de21e8277053d0346720825301a20aba18ecb7f04d2290a189c43b066906f622981bc83eb3bbc0fa8214857700c415d42ff80020bce179818d030e3612179cda5031235ca178c413082223ca134c26b04d2260a176c43b05f60ce419942d5881e2662120c24113d90b0e20a840f12f90ace1ca8f0685472cb426e8ac283bf0a8c0ef8ae68547077c469822915610a8655d8b230a662c4206fc3f101bd0a7e274829d8a222a4214bc28304ef0a2c5db425984b2235c10d88c884b3088c1148ab281a30fcc03040c981a20322120c9e30a66272a10fc33d1d2903260648020843b059426e420388760ce41b241e78a6623e20f0c21f0639076e117852d039d0706309825f04fe064c0e087f883af0f5c26d405f87a6017a067c283019d072e4a9896f02ee24ba0e1c5af16b90016002839a830738f4175417d883214cc2c040eb8d8e15bc445857f07d2070a067c27f1545025e2888096806705ac0ed8032815710b4055822e800b1ffc067814d000900ae148855b0b51007628982b2800b001441c8743005600743ff81e701d6195c0eb40c184ee102a015c02b108e007401580c10b361c440a280990edd030642388330762072a015c02b018103ae38883b5104d00ae0be84130ade007415182a108b600ac0f086c50726044431980eb01fa060a0f0c633005611843ff814701d602f410184dd03c21f62101c0fd0ec107861d484dd0f9e05543a840eb90421d7440781550752204a015c45f08c2116c01581e10bfe03ac10e41e1882600ac2b782a305421b141c987b30c6604443a682930ca6079a0bec01d02fa07820f3c8330752209a0f0c83303c2079c1d485ad08be080c015821d8c661e7a101c633101d079e1d8871083c320cc1d783a90762079c0f081470fe218cc37e41e783f6091c07e87070e021f8474d40fd886603f20f0c1e10c661b9a07ec09501f907863b283a90ec105f606086330182209c32b85ff030616b421e84130ade0a8c150839302f9060e088876e82fb1b14075c4dd0fa903060c187108133115421782ae812f064c00c402b89f600aa00ec01d0e86030406782031066060c04b80990dde025c08480990e0616b421e817c813316b432b809908260a84151843d0ae204441c9869508ca042419c881c813316b4092827306261d440f38760812f16b421e857100f6026410e81e703c203ac337824102221b4c2748259012e195c3a842598a221bd204cc42f01321bf40a386e704ab1154157421d8fe21c1c0a386570ec1080e4238e630e8503ae15182a1083203ac0f0c29d054610641ac41d7828e1dba0e5c59b0e2106ee28a82c28183213406780c1028e1ffa060c0930edd02960dd859c803b1d0c0528633014a072c1018e63000a007420683e507d22ca472a81d7107d0076002829d05460a7c00e807b01821dd441f882b0cb20d6404987eb0cde214c33b85551431030600e807b053a0a8c2b780c106b219bc33a86770b9e025c03d800503c21da43e986590a661f8c0e787f683c30a7c15280b101ca1dba060c00510461d8432c80930fbe078441785550181007600282a3053e0874411882b0ec2203c21c801d0fe202c42d9879f071619f42ce421d800a087441f8817000a0a7415185ff0fa614cc3d380a386ae3ad4051421d843a1dd4093812507de091c720421d88720a8c14f85ff043a19e41c580b1003a1d543a885b303cd087614e82a30ce21b1c1ab85330f961f243c885b30b39080e05282550406398c10e425584060014731883e840717fc22281110406075e002882303ae1f4a0e5c0a5000a10cc3198e551cc6042404a80fd03961da441f844110461f4c08881d6839701ec12a88470eaa16cc0e540fd9d82091c09a82af01fa000a0e5c2a30ec2072c3a842558872080c10ec1471009080e08881470fe2075c3e441e788320a5a0ebc56f053a0a8c15084190a660952052c1d70e210286328828f085e39041fd80a50141030621c82a3053e286406085cb048218820f2c25700c1078641585ad105d075e0678183829e1ffa050c0a1062503f61fd80a4819f001441c40c185460a7c07e407d85fe0122015c29d054210740f3859c800b1ffc015884d000a174440e402b800a2074151802b074e01f40848e6303f601ec423824704e616bc3ea81cb05e2033c2e3876e80fb00ac1d38571053a0a8c14f82a10e86043c10e83cd05e220cc20d8443072e19cc2e5835906ae0e2c1c4807b010a14b4058854d0aaa1f543f381b104660782015c005103a109475f876f03ca033c12c809500550016002807d0781001606080050ede033e0a18710800b0304002863304050306228800500fa017a002c18308a201f4002882f018220ac2d7841d019e10a439c810f0f7615c415182a105a9033e03e8ebe8183109c0eb4005830601f475f80cf082e))))) (q (q (q (ReplayFast.packedGroup 6 0x58c4e44127837a149400580750b5602b40b189bb00d2296a056cad5147e2b1c53e80a51571006e5a08b07003606d400f846680a7068c1c8403b80760e6419a80490076014c29085190bb613dc2ba8a2b046e06cc148817b057e0fe41f7805900aa0414085800b0bce049c1b8827914de07640fe816303222b545638963064e1b0204ec22b045a2ae201dc0490cda00ec19a80490a32147c29085db015a02720e2c9bb00d628e2056ca2b123a126c2178ec1048e262448c8244813b151c0ec8a2b038a34cc6d78189025635e201dc1d3013a01242ed85210a3e14643368a2b03b600ec17f80590c6602b20edc2bf0b460fe41f7805900aa179c0f9837683a701242ed851f0cda151c0e982910076076a0e9c0491456027429085190a3e19b415f898907de01640288245024e3af417980ad83fe0cdc00d409d8a42146428f80ad0092074c1298051020e0274030830308020fcc25941d38a42146415f85a307f20fbc0e981f389623b1a0e9c059020e074a056c5db009219b40f98ba7057e0fbc024805500a203ec75e81db041e09240db8ec1015907ce2ed866d052200ec5d381db8ac207646998d790d4236ba0b7c16f041d06ee74f8138819337e46ec8e0f05ae07fa036c0c90c81012658e81db14de2c7414381bb009209d403682d10b56098414189050cb21a8c14c86430da60bac55241ab851a15c40c9851100d60d3c0f981aa87eb2c844d2813f13d50a1e024827500da102c5b140b7888602da0e0c511038101b658e806d03b7052424141239c860c4a066c26703260a1a024ca6f15a62c7424281db019a1584024859b07ea142424e823702e6195c2b384d302461b544748d348247099c5548af7134a28bc0c981ad021e058c5d1812287eb03a403640cd8092121407481db019a194404784a1085a127a0b9c17300dd0e4625389f683b7076c2518b1c811f06dc0478390848b03d400541db809212142cd89a080932b4c58e8aa5094a121473181bb0092134c13380e9032626840878af516c612341fa81ad0ae216ac0368245086214241f681da809303a42da801d02aa1a1c07986890a2a012429483bf00d9129e1948bbc894b121432c81bb9cc606ec58e44a3827e279a036c06d167d02ce065806f01660b02250cb3f00da2c7224fc50904c512762da801d0d0e03cc26b80aa89372ae40a189c88933050c19a4485963a398c2424497845227ea242c485120906a614581a8892b27ec0d68a02892706bc36b449195522bdc0bb8a2e890b05244d0446d82c626d2199c2991d5a0a0c554426380de0c6c15c8301004107de72582ea83831544334831680db2a9419a81c100da11b45b1848515ea2b4c351813f03ee195c4f341f784c6107c0878b590886112c2d58583169e04c617d85110631048e1a7862f03ee195c3bf406d94de097c0e0827f066a11b40c98483083e018c09f8b630ae2048c036864502ba16ac2b88063021e064c57a89e7035a0ccc0988b4f09ee10b473582470ca62d64143c511050d12360dc856115ea05740d7864483830cd40e08482891719644e441c1827e122a091c263021e17b40e08122891719644f344859342186456944839cc6268223ac001061a34ba236ce63134204fc04989e68377279c09f89a0823f16d40dd811e81d7099410d80eb175d119e3198b36863315c41a083190aa1112e14188ca8883089c00f440780a2008204dc19308810236046809b00411016529806312fd0fd65698085169d0cd6470833511e10ace20282b307810cd648288b9066a0024203809307ea242a203c4070012024c22588a509f6167436286cd0da6185c175863700c621b2225c27f16fe243c43588a7088e1444175810f0326006436d86df0c3e192c2e381a702ba0a3c02e88d4880f22e4004862b056a16ac48682eb0dae1b1c225890a866b119c45c8407066a16bc0b2844b8b3a2292167c44b059d11ae0cf859c88830d2c30186c4877711041dd446790fa116e09f8868886b112c0c982cf8a220b3a0f9c1f308cd0c5e22082fb066e0c5a173c10f04020d0417344179156155445a44078c562432201c40304421782201c887044e22fa1fec22111a50aa627282a887ef09cc76043f58b5e24321f4c85f11b6021446043e79b4231741858da886cf0d9c58443e588fa0f921e8c14b07a10f9628a818087a30abc4c943c7855e27421d0c14f16120abe0a782ae873f16cc0a389ec855f09dc15740b7816e15541d0435589f616fa157c39f055e0d521e1c1630d490e062998380873f053c13b839e876f049458b439f829e0e7a1d1c2eb12ad0e7e592812507460e7c58b43b5974a2b9a1cfc65d0762398c1cf8a93034228da1d1c14b13010e7e208839d86720c521cdc2b105d6252a1b1c33906c50d26369834915210e5e28889c2872b051c470436b86d616cc4d5437594ee16c452a436f95b21674520436b930616b44c24313850a1812167c06b003106be1458571035d0aa62b782a884d30ce418940c5875a031211ac25f04d108c622382ce80bb15c402e40a78752029a044c0e9011106d613f8281137d058613f82811385056e13f82830502271208fc5b5003a09d411a811f07e208c4282815b02c206d21b3c5b316890d8613f828315390d7619c833b15f90d660d38329034908d613a811f04690d5e19c8b0886ab1164105434d8822) (ReplayFast.packedGroup 6 0x2c632c8619171e05344b98657133e026c4994067829a398c0a788688033053c0a680190b6216cc1b585ff121d00660a680670bfe00644d4405d832609fc110817702ba190c324861b09820d64232401980ce17fc0a6894503260534033843d0bfe2dfc13f84590cae16f44cf82eb0a221b6c36f86590032187c32589730ace069c756855518560172033c14d029e019c454890f10da027c02684bb120623f447a83a90341019e0a6814f087a049c209806710ae027c02684bb1142227c44e83a90739019e209843d029e09840c98173024a060402682eb0a221b5c36c86dd0dbe006436385cb0982192c2ce8ead11de23b410c83a90682119419282a5071202c40f8854d00ce23320c0c14d029e218c0b2c1650b3905ce0a6814f097621a2093c43d10d6027c139804d03f62ca447d839d11e5045e29f820c81cf16cc56c40d98b560b4205fc41505a902b62de8748813b16cc4d3409b8442112a029c4210ade099c03180530b3a1b1436786350b9a1752034c28906fd014e27d8063033a167201dc6bf033100ae00085db054d006e024802b00362ae44fd8ad70be2290c53e803b00a604b424588c5013a02b2029c01b00562b5c02485f1147e29f421a89c88077006c53e8049148600ac2f88ad715721584056401b963a00ac0248a35003627c40c88a39017e29ca00dc049146a00ac029801b16ca28b405f8aa68037014c0248a3500d200ac00d89f7145e00ec03e86c709ba288c32c80a111260524498407d8dae0baa01dc27f0ade1584501803b003e112c0878a23144e0264498401b809228d400d822702c60ccc32186450da6186c30986c709ba2a9413f8193033213dc15382eb00de032c5a88e8d05720c041ac8491051e0362034c02b00d2294c5478b2113ae064c02982ce80d300ac024806913e227dc51780e7086a26d2034c049146a00ac11380530666190c369806916ca0bac55340698056089c0248a3500a60ccc32186d3036a089c01589dd00a6007c0248a350666190c3698aa500fa050c034843507ea18cc5a8407d85d627aa034c2eb1211014e0d1802b95a600ac515403b941a09fc2b08495022e0572015c093163a062c00d803b02e6089c04d80690a3a014c148801b044e2a9413f801f019616a4015855f169e01bc74682b700f9014e11b851d0a46011c0294069844e026c0348127147226ec13f8143003e228c009863314cd049e0bd8163048901a601d822701361a3400f812702c601a45338143114618cc0094127803605cc11b8d368077089c0248a350136006c27b85190a42141c28081810d1a0a643228613007629c41e18aa68077089c04d8049146a006c28385210a3214040c0868d0532191436384f7003e0ffc552803b1376299c4a181430c66228a04dca2b115e026c27b85ab0092049c58f857d0126012458f856f151e294c0c9826702c6006c4eb81110512090c0d68ae5052201ac0c7850d1d92187430986290d7a074403d811d021225fa093c127031701245b041278126026c2be856f09ee16ac5528a6f009228d400d81630316279c093850d0365049e035827f1d9204fc30e8127134106ce148801b031f032c15f418b8326058c13f8049146a006c0b9823715ea2e843b541278c5212f4084409b915e006c049804901362c7c4f48a71154e28d40b18193033218541f68143027e241c4d181090c6601ec0ec81d08137006c04985ab0ade09ac04d8a53151e275c0b1819302220a240cc85e50c2206b430d8ae5052201ac764850d1cf60afc2af855b07de0fec094831a8137024c2d58aa5013629bc0b1812702f60912093c01b02e608dc697409b8b5629bc01dc01b0a0e1464280818104fe058c0c9803b03f6091c4c48244807709ac2b788e70bca06b44e6813f12e1006e01d801b0136012429a8a0d13f6062c11485610cb20cd204dc03b009206cc04d8a71147e294c51c8a7304d602fe11380ad83060cca04dc01b025a012404d80ad0ac2049c24583348137012405f803b044e099c19986450d8e026c32186d3037a099c02480bf044e0ccc32286c7031e026a0dec2eb1685063e32186d3009216741758b6481372a9c2ce8a98803701240d9801b145a27c44fd8a1d136a27dc204809b0315006e00d818f147e089c529418f803601240d9803b037a29f44e4843515ad006e07a81b3031e00ec02480ad017e277451a82990c861b4c0df8d371872148423a801a813715bc135859d0222026a0dfc163036906f60b18267044e2c1c5478b21163e275c35c81930ae213ec08885e5033206fc30b86b0831f086401d8049036602b40c580bf13ba28d414c86430da606d401d81b300920864056818b017e277451a82990c8e11dc07a81630002063c2de823d00b2042c0ff82e91ac502fe529816314a602fc58341b594720bac53941b38076068e024820a83231bac538418b945a27c45068a1d014a27da01dc093007505e60bc818b031a061c6c7418b9aca062c69241799b5634bc0c48d74824f027424b8a0c80d311b44dd401b8092277c583801b093100ee07a8069007628ac5378b3f024e2b4a029c929038a058c69880531a35049e457816308ea30e2034c23700d2148c0bc817b14562b4c48c800a817f2a3c58f8193069501a607a8237043200ec024823d14560164028810b01fe049c28e80bf02f6002c0ff80691376)) (q (ReplayFast.packedGroup 6 0x1744de418180ba076c4e5401382e2116400989ad177a18f20b8c171138e05044af4171828e053448a405d81260172029c193021e014a066c9930b3a251202ec0cd00ba1964573405d819a053402e86330cb225ca066c05d0cae18cc0c08171034207c408780191522033452a41f180ba18cc0b8898083432c940b8c1710341074e13081228343053402e86331351060658b814d133d05c600c807d84be048a02ec09300ba195c07e843b02e201f40c08aff17522a2c1ce8b0283032d5403ec05d0032195c0fe8181034201f40d0805d03fa06042078019087603f41d4839d05d61b5c36384dd168906860fe805d0cae2e0c07e8b47040600620c0c657154200640c083a90419060607e8a9a82e3017400c8657087603f40b88a9f03fa2ca40c081a103a60e7452f41a1969607dc32c8af083032d5c5358b3d170606820b8c05d0032195c21d80fd041e05c40e981fd03e105c6107805d0032195c21d80fd03fa05c40c0865915e505c620783a902e208a41ce865915dd08a65a3820384062d9a107c05d0032195c07e81fd15420ea454d820d84062aaa0fece6300b907de12f821b02462d5c0528b3c83e3103c0f882eb062a1b5c19c86c709ba298a0f8ca79040629920c0c21b118605740c18b5e82e30ea4207825f0436048c461815d16920d8c32440f384fe0a0c4ad40bf843625ca02ec093017e01740a680f30cae2c32079c05d029a02fc5aa810f03b62adc5278a8b019a1964571405d817e01745c6898f133a195c07989968247086c22540f3867203cc21e831512a102fe02e8b8d017e05340918b250cb2006408781710302195c5284181852e08042f586d3053a0e920b8cae1149a2a2424982ea82472c9400c8571075210e409183570629048e54482e7146d045e0c089a8817f196402e8b8d017e26a44ab81170cae250208bc2970a220bac36d861f0cae045a05fc019075210e405f839b0dba1b7c260864b08ca048c19c893c82470ce4133894f12f625ac10d8eac817f26544a48977130a256c10d833902e2057202ec0bf00b901f610e8b5a80bb024c091805d029a2a4432c814d021e00640f88b1303ee01f20f8c019046a0534087820d03e207f400c420d964e2ba452c856f09ba0a140d6838680bb048c00c805d12fa260c4a684dd0d8a024c36982eb1309017632c805c83e308740f8405d82460064049805d12ae0bac36f820f0c9624fc106896c841f1b5c36f86c70c9613740f88975041b086c0ae41238246053400e8509041a032c728420d80322a445928a5503fb043c17586d7035e2b9a0fbca4f035e2b8a091c01d024505c674b8464824719640b8893b12d226144a685110246249a0b8ca8700ba006412f81711296249411381f682e3006412f81ad0436112c14c86430c8a1b4c31483a502e20734296820d048e194c4cf41718a2224dc0b1892080bb006421d897712b625240ed89ad126a01740b1817083e7051c48b41db8372076c0e240d191c20e8406841db83b606e400c41f1928e053452b41db8bfe076c48b40f98d2a1a5c36986c7056203e20edc141028a051c0ed81f31136217c47184bb009a04940f888d883e717fc4d741f1969a06820edc147028a26bc30c88e083b3014412d870c83a729b41d48a6883a30ebc1d48b2c839723842d9890a81f3233444c859d11a900d607c80348393397c1a341c5803207120e3c2a900d107160e38147038a23820e3c87d038b053c0a2845903220f1a091c28b02460e920dec055080d06760ce8019037a051c4f241bf827e267a0dec19d162d06d61d088ee836704fc4d4419d8366051c0d9819d028206d44c041b38366067400c814d123e06d62ff8124836700644ec41ab8326175a0d3c11105d61b5c36d86dd0c3e17ec0d5419d833a12ec4d741a393b216cc4f6419d803227640a684bb123d06664ec81411301064625d89c080e72a442d98aaa803301cc00c8a90831f122443041358142024435b81348317148c17f407380e6006455d40d9858e378a039c09300e502c61d888e080e7006405880731649029e58b83af160101ce21e86590bfe116432b807308ba16ac1058b1704ea03642c1898116222b9c2888b09021e062a039c6590cae0ed42b3851105d61b6c30f80a7031e0cec039805906b901ce22f845900e616f471483d514962b7c1898a06831f196432b8567076a19642888ae71c360ef40e48a0e814f17fc57f82c3031e0cec21e85ff05d61b6c30f86d90b9614440c88b17076a029c5718a4f0626282a0c8c05912f1063e21e831483170bec18c40a7882a043c1a083a9014e08c41c440f387522662058c019016203ca0c0c55512e5045e0e589b081e723841d084bb130102c600c814b11c10066058801914fd00762da801c8163024c00c80b101e6045c00c814d0876195c0c0896515b62b24567859b05d6104419c81c7159906060c082eb0dae2b24363836e8303195c21d8acb15a22b7419c8a450b0a0ebc02c8ac481e70064058811701fa00640a6893912ce0bac28886db0cb2187c4ae831312450076079868709ae0a4c00e83bf0a1202ca08bc019029e231a058c5b115b501ce13a81168033006405881810bfe01ca0c0c8b9055e2a6a058c4bb003201ce0a689568033024c00c406781aa01ca00cc01900ce186405881738b62049a058c0670c3202c4093c14d1351) (q (ReplayFast.packedGroup 6 0x762b8856f16cd004e32d8eda800316ac22c8013041600742d88001049e049a000c01d0b62004c0008b5d024a051c32b89ee803b1164009820b0b5600741688247049e26040008b17043e052c32988e0803b00041db8b17003a195c0cc401d80261164731820a8027004c00085ab0056017400e824f03e501760a6814700ba04947318155122d01764f280af133d00ae06880138002004c015805d023e398c0b8402b82be039a009c4630b5606e4039802b003a093c009402b81da06e42d5807314aa01742298463012607ec0d18247049605144c482c101de072c28a855900da04a405982a1005638540ca8c7280e700041db805d02aa01cc731819880e701740aa81a30282027431981550346050404e85ab02f62b9c0d6807300d60a2408881b908c611841508547162203ac52a81b90a8e0d9c2d5807304ce064c053866704d214344c48247016103ae1e78e0881630d9c231846101d602c4600863481630ab433785c90425029e2318c010ff101760008b1680870d0418b82ad058a199a000c103014e05cc00081b9014e260400c821e8003040c0538173026a040c05380430162238402e850900021a6458040b1814e260402180b106f6116405483dd01e2118c67840f187d2048419f400186760002055c1fd1649010e08181350086118c000cabb06ea16ac5078163000205b42ed847d08fe02aa021c0a706f60b0c0218aff1622260402c83410b5604d42188509045e029c21c810f0a5a118c0b8808506b619bc037831b01e20be45ca83928087040c1ba80a702062604588804308722c942b882e71575000e001813682e300640b8410d810a0434100413588b2040c105412180fe020c4be40e781ce2aea081c103028e040c0a080a71301040e0538093122d03b604e80930282068a071ca4d156a058c50440d99276257c0b18926814f398c05340c78ade14cc07640a788b2029c10540a38a66028a053c0930346029c0a281ca814f0164053809303460dec2d5845901c606040e583e1077202d406381a105960364075cb010b662cca071c37b08b218cc05e83d903a2151c07181470541038e2318e088183291c4ff8163155d029e1b380a70182072a053c0a701a3024c1cf40a780b2024c0d1836700e60d740358b2306f6029c2088b01058e0bb433383e30ce203443198b1081a30d04156810307b5031e07181df04723412062c0c70071024604880c501a200a40a2814f01d612ec4e340eb803e17f2068c019018b03140498091029e0cba062c0d104d60244062837b028a053c07589d9005207ec1238413003e03e45898a8b05d61b5c36384f509ee032c72040f983f6091c09a810881d703ac04840f78da60e8c4d440eb8296053c4c040e5828a053c4ed40d18122053c59180910296053c14f4091812200a400f84590032064443a81471181024600f8091012621f400f8394819f238c0a3887e8123033c06884590b7a00a4084837b003e242c0758091072a21f405086b701c903ae0dc84590a8e23fc1ee81e71c4d033e00f80ce81a3007c73180cf847a21a2014c01f02420e540144033803e2382014c0d1047e007c090823501a200cc00f8121038a049422c8e6301d6067406780f9005223ec07b83a9044e029444f40cf91ba240447b80cf088222420cec8ed11e623641b08441111903e621c801f0242071407c8339048503e61ce890e81d722cc45688bd110622ec14182270a6600f2019c01f024208d4068887d03b6048400f80a11cc603ac0da81c9048a03e41d3845f006600041248163033a2222124c8a9113601f444c40f9803e04840508e6301d6091407c81c8848b23d446c807d119903e619c80f8833b100c05240f9887204840ce84650b0a03e445441b5824206d445e41c98392243a121c3650b0a227a0dac121036a22c211fc01f024208d4731809310ee21ec438887310fe0294113886e81a3007c09080d0847b053447041d390b2053445641c9914e23540e988e2836b049409088ad1176225c20b81c90b3903ae0928121116a23744508901036a033c467819309f603aa11ac181003221d2118c297152a0a14574422980d62a5210fc141096d083e12f84ea841b0df436b40d9875e0362101c42b04c5005620c8014813b02744c041fd86f60ed2089c25f022506d609281b483570a140d541f794361a7a0f8c4190701073614081f6838b0d3419a41a1890e0f920cec2f1066906060dc81c482bf06e40ce412181d20e82060c305055d017607483d0803f007c02e8a54812b2c441568b0080bb007c0f8805d03b603042bd809509f604840af86330a8e0a840c0845f1c2a148470f41818c660a842a383cf1c461484713415f83fe057c31983b282bf1674366847b0d9e130427d815f067a161421f863313a5048602e801f0182025402c812103fe029c5bd4095803e025458440c1803e03045914121887210fc4ea401f828e06840a3805d03e204840c081cd0c66278c2ce86cb07da007c4db41cd818207f20afc33d08220ab410f83eb0621007e299826102c6089c0e6823f003d048604a805d028e2782089c27d179d030673181f080db114c060857502260f241a1815f09e60ae4762830100d902560f880950212022c0fd824b024107f602e89ec8243048420341f7851a0a2454a408f818e023a06cc33b01b107c602e8ac08343) (ReplayFast.packedGroup 6 0x2ccc54b813702ca297209bc0eb0b22079c00481fe82632824495813f136500ee0b3853109f200ea06dc1810281034600c809f003215ec2de820b026203440be80db02fe05140d6814f029204dc0bb816c829f053c0bb80ee826305f404c8567047636da04fc57b0236027c026813103ee0f7404985bd0132159c1058e2883f309941378124816f05dc05b863103f1036e22a80da8243048451841f3890216820f7c18f1e690486512853313f903c6078812112bd01fe03f80831331079e59985af1669033606689a6828b082c2de823b1af504c60a28130831336b40c48d7683a3074448d814913a101961f8806483ab07545074085810a26020f0c14303bf052448f41dd83ae07fc155830d061231520edc22d044a2b9a0c3c30d0612312c61d818718a9075e6cf8da7061631620e8c14303a1075611682231409074e11d81dc83a304f44bd41cf933e2c5c09f89e48267073409941cb83863afa0a8c3f302a1072601582a0815f387c71880af1bc1071e1f985dc838b27445858a89160a02ec57040df81be18320b0c2090bbd051625d81828033012400c4129828a05840a481288387014402a8101020e04620e0c061037902ae1da80ab163506fe228854a836b09b42e1819a835f08840a741ad81ca05dc0a541a3803e068603e819f827e02ca0cece0f18f60c2c6ec41998002065613284788323111c04b400180020b32024c0010091060e000833483030004202417d800207ba0bdc0010d6505ce00086a282e30004346416d800222da0b0c0011345057e0008b3e82ab0004541414f800225c20a6c00115d9052e0008ae4828f00044eb414580022c7a0a0c001160d04de00088d0826b000448441318002219a094c001120d049e0008904824b00045294123800227da08fc0011419044e0008a1c81f3000454c40ef80022552072c001151d02462d789a8810b04f44ec407d80022682021c2eb1c7a083a01ec4251d7d00ae00d801d803a113c767801d0122024c01581bf13c900ae049802b007a113c2e8805f027e27b44f085f313c500f604980f8805725944d3844f0b720f042e8805f01ca0e9c4c989990056262a00ec091003a2d744cf8acf021e04fc4f2835315e62a840d786450226070c0048b5a803b00f4004803d06a60244130801d05ea0214087804315b62d9c5568afb16aa064c10d81ad040e047a021c091007a0d4c04282f501de01f42d5830f008501f622883530086136c1d3807d15f2075457840ef88a20d4c3358ad915622b3423582b115921b640eb85cb05922b0a042c261135225944d389730b5e048a01ec091007a021407789cb13de15c42218ecf07060f4c4f180cb05ce2782077c091007a04fc042c9a9123e255c0c98111088615c4767838307a6266406581a90682264c3118682807b03bc0b080f9010a04fc4f689ef048210842d7803d044e11a2042c3d308e616ac09f808513dd03e609f89ca81df02444d489a7123e255c2d78434812329b4048801b8002006a048ca41012203bc4a280f9012629da08fc62704e103e607c8117827e27b207cca77089e10842b7810f00be04fc4f18241078217441a083a713c22fbc1ad40af85ca07fa048c001003629040778a6d128a29d4048813f137902462d7835301f102164e182eb0dbe192c10789b68087114402f8353010a0d4c12f8043133225cc05789a6810b16ac2d780e5022d010e087844306a6010c75f840d023e01f45428aef15e20bac042834101221b5a08fc443168a2be4555813116a5010e1d383d7022e108408f8a8515de2bac5788511010a010a08fc21b035a21e454f8b2d03822ce208bcb4515f22aac0e08b3282070cb41c440f980fa2922077c0010092002407740cb8a12032a077c9bd01db04fc4a240eb80022cc2073c00115e900ae1a08419005503961eb8472815f14cc20c80ae81a3000451540cf800229ba059c00113cd02be0cf8502814f0d2436240a38b5e2d5204ec0011549026600087808123106429986710d8e0c7c1af830702f901ce0008b4e806716ec12740298326115a00fc001163900660008b60802b2d8c000c001003205340a780a3002a007c42c81830032053400f814f0146051c42a80a710ca039442d865f10ba0004089401f814600640a78147046a007c0008029014600cc03980b1000200a421980a7014600640a7825511ed01ce00a80a30032053c00084dd0a661b1436586d307da0bac04e4033800200540518019029e051c43982eb0dbe192c107886e803f000401484331cc6029c0518019029e033c12a8900802b029c0008029014600640a78147029a01cc43688811206398c25d81090132197c48788c900f623f446b82590029006600c814b006500664c080a3003e0004057801900520344059809101622c440f0821d1502197c54640b381a2000405780190146007c04880b31159034600080af0032028c00f807311ca029c58d80990cbe2c4c0f080d0815f028c198401f9302398c000801f005202440fd80af1632091c22a8e4081cb00040ed40d180e62ba2059c8dd05d6026436b835111b502c604c80f8815f0394471407380e6053c13b40a780020242051c001003d01ce0198147012601ca04ec001012200a40e988b50212197c03d81cf115501ce000801f10f900ce000803280db04440e3405d822e267a015c2ad0145)))) (q (q (ReplayFast.packedGroup 6 0x3a40008451020601bc00182d3174e197c058823b0576017a001c00d00de000400b835303060524000801700de0d4c0c18003037e00342288b0900ae040c5914057809e010e20f8a5515222c440318042802f000400181bf00de024c00b805707ae060c0588a0f15ce2c5c5928a91016e2c4202bc093002e02ac000845102062c8c2b3806f08e614840128b09009f13ec52a40178006003403780590292060a001c00108a239041298017039601541f980610005005e1b6800f002d010e0c98080805f27cc53b8a49013629b2006c00d14aa003451d8001001a251415a84291d0e16ac0178a4113e6010c53b402f800200344a2842907ed0036006807d009e0004228800d053616ac049802f0a4226041308057126626a44b9809b133d015e22884db051e19441a9813907be0354101402f80021144006829b0b56136c049865f079a0484058898104c20a6407b8642801b013c000802f05ee01dc00682d30cae035c016400d80ee000402b807f05ea003476f4027804e28a203fc0010852072c1ef40578cbe0d4c05083de805f00bc00085ab08a2040c4c0805706a6060c4ab8933045a01fa02bc093130203cc0008451020602444ad894b12b2253c4908221083a015a048c9331302000401785ab08a2040c026807f819a057202bc959129e13ec2d78194809b08844b9402f800211cc22884710846093415a8103009e024c08a819703860db47578e4103063b841bc825104a60a3c017816103a6260411d80b1009a264c02f83e70a3e01fc4b0404f8126000422881bf1d9e015c02c836d1d5e39040ba825104f60a3c74f823b01621c34027806f01122602037c00106da114414d84db0a4217a40374089934e02440c4405f83ae03ac02f407d80023abc0fd407786da0002039c03d13c60254051813f133501c64f1813d028625f2033c23303621c34123816e809f099c521404d81520222024ccbb199a05946584027804e281201fc04f0429007e13781630456020c299838d03e1006e0c980690bb206a200cc0370c5900565a38b6709f629da000c0190002006c00a86590bfe068a00ac0150306012420c80cf003e01dc0bd8149007e066427d815e807f033c00f8001002a01dc00d80b302be02940774001802a01dc00d8001003207e401f8141024a051c27d859d0d9a039430b81930336036c2ff809e807f05cc00c8049083201dc0b88195009a00540af4001819e000400a80770036006401f81410296047c2ce81050d8900fe096806702fa04fc2ff81af007d019e00c826f03260a240528ead0226053432181770c3601ac0d24001819e04b400a804900ee006409180e5000203e40aa8419044213ec0ca4015803e00540338127029201f200ac09d003602f400a80e70cb2068a00ac0cf00ee006c00f80bd00fa067c0f480ff02ba190c36982eb01260052033c4bb0035012603980490251013627d80ce8093024c00d804d00ee012403880670cb203fc08c809880cf0344033801f00fa2e3c08540718036115432b80d101ba01c2094c01b009a068a085c04902520524328842102da04d40c182eb041a080a040c081036902ce14783f707de390203bc0b300ed041630d806b035503fe0b9801e8167006c024820b0bfe024c00f80b30286049a03bc07d003e0124105813f012602ca02dc2bd040a108c0f9844f0b7211ba018c03100ee0af2020c185035a0464085810500b2015402080ff01fa019403a80770392065c2a3805b028a371c0a78e08828b059c0a28dd080b737c46df805b1bd101de2118076826f01640e481970a8e05fc6f881371bd105fe0bf81651b8d055e0e485471bae38840a78df68083042c08c83c101fe042c08c8041046606140d081ad08e616ac10c80fd02ae04fc1408b7f03130a64066c6450d8e03320abcb23164a073c52a8b0908d62b9a07fc10b01fe016406f81188083016408c80ff0216010406fc44d00ca055c06f40418232042c032805500b206140d081ad0232042c08284730082108c2a040418312065c4f08521008106260e7818913c5061608c810b08e6136c1fc842501fe04140ea81bd0a4206120eac079007208da0d6c119020a17120d0c11901fe0db2043c1f3010d046608c82330035046600f810501fe014411b80550bfe04640d04009866e00220c4c3ab00110606170800882ff0b7c004416785ba00220b2c2db0011053e16c8008828b0b5c004413785d20022086c41f0219037e1e680de80db112403640ad815a0fa2090ca870461040e767804881fb0e0c0244097812e0122011c5b9004503c62d7890a805b10a42e2802d0b250386083810b03b1016e1718008808b06246984017808a1adc2e980e0801f003c00b805a81d70c3435540ad81d203c2044c54701120484675407f80fe19aa04cc099015902c605881db07fa2382058c1d51129025e13a85bb05a1017e0eb8c550612315a01ec2ad0013002459a803d1601002658080eb0b7207fc075830f152e2cac31580091d0e0acc17d898b166626342068423165e043c2b78b2d07762974308806306a900f609b80eb03fe114454b8009166605145958425007a0e9c17584470a221b5c36c86c70b9602c41a980fd00be1834575898b165a2cbc087842114ba0d042aa83190206025a058c0eb03fe002459988eb0292262c25d80b10545051607581ff0012) (q (ReplayFast.packedGroup 5 0x55a008c5e300010036000805500a205d400681c70042092c030400b8306005c0048001079a0f4c1eb83a70082014407a8101020e065c00585c500560364011801102de094c0128291004e007410b803e804f13b40438214803b07242a3801d009204bc68a40258b76040c0a883f90072070200ec547039205fc024812f1a19004600083cd07ae041c2e2802b07a60e9c0118257036e06f403083f307f6054474381030b5607340088b22802f00240c18051002e04040838066802f01440008065038e005c0de808d0189005e11981b100c2094c125870d01f607aa00ac117134d004e00189d880130024020818280232aec4c08b091522014c52a400d81161712004c0010306000c006805900a2002421381030b7616dc73180fd07f639dc1e981970026007401b851f0021004e083805504ea1b240f280e08013014402c80010006004c23983c10b56148c2908e77002e00245308a9b168e10d44f0400980120094130802709f6005455589ed034e2be2013ce071c1a06046f3402594ea099401740178ace000c59180ab038a013c012401380b2000408383d30b8a005c0b4800b004e007400940278956078c5bc84ee802700041e983a70026072406c802301c60024548806b1989008e001803c802f000400b805907a6065c08385c5074e015400180231d0e009c0b5801d0392151c005804901b200d401ec9e3137227444e389d5007a0d04086403580d62a42013c3f307e2041c0808079037a244403040238002000c02c81070b8a0f4c0cb8017004600dc1778121171e009c09f8089009a11a2013c9cf03ba2782011c1210002000c02c8047020e17141e98197002e002c01a8023006e00ac0f18ba70a4a010c02e8027027e062c0bc818713c1010e5c785670192010c6768089023a316a021c18d08d100de2b381c5015606740048dc902ca37aa011c5670002000c28e8517091e11fc2a18022806b159c000800309c62de428e802383c600740e481c5015602bc0398dde802f000408385c507a60404023805100b2085c1088609004611f45bc81530016078c00e81c9015603046da8d1903da3662008c013045d00360c1800d018600041e681c700b206f406f806106f22442006c0010c1a10341e684730a42148c28e85ab0096004416983c1089a040c00180f5063a01640cb800d00be04c402282ff065224a2006c9cf001a04fc05f804d1245003659182a1014e140a001c06f0006003432b8182801b00340a4806f16120004001865f01d202c411d82d308a2040c037800d0236005c02b803500be13dc0214035806e00d202bc0ad01520a846754035806a078c5d581ba802f) (ReplayFast.packedGroup 4 0x1c212860d0006005c0e78011000a000400384250c1a005c0158097000a005c001801d00060004008800700120f4c0028017002a00340ad8b8f0886002c4f183971386247c4de89ed06820644274810f0dae1b6c36f831f0c3e192c17c832113620a6400c89868017000c0028017002a04fc0058956802b00742d78014803b06cc4f740178012004400b8006800b00240088007000a005e0838108800b005c00e81b90002002400883d3000e109430680030b5611c421b8b1113b226045928a55162e1fec1a0841b0222032c54883450ae20a3450780051645007600b85ab0002001c212801108e200241e9800313b2295455d80cb135a283c54882a10a8e058c0358c9c802f000c4ec8b2514aa10d4548401180222382002c06b0176064c288801b005204ec0d4803b0172154c2a781590c3a001417e838e8023004400e8017114a10d445c4017803a005c078401d921a004422d862b0001005e731845b0023000c43e400d936e003409f8920801b002c09f8934801701ac0c880ec8013000419580078306002400b800b00b2010400381f501a601d2003c00100ca001c2268372800f01540208059000201940038031040a016c07d847d02560852003c04100020f0407e81c70022003400e808f052a07040f7818f0256001a00ec059026e))) (q (ReplayFast.packedGroup 3 0x44400883ad0682005c00a803309762c8c0038419018e0e1417c84de802b001400980b5001a002c0088341088a005200bc07b010612a400340158ae2044400d80690c722932008c01b149d00360098001001218ac0e6800b000a02d422281110452003452c8a95162604cc58583ad068217e42fb84e50d06187c2e58ec907160c8c5c24009800a004c09e800b016a00040018071129a0d0400489850b6e1744591806d03a100360058005000218ac01984bb14b2284c5898b23003e2afa003c0071479002e0008423000a004c05a8e871522295400d8b248013251400d894c800f006c53d40058002001c2e880010022) (q (ReplayFast.packedGroup 2 0xf2c00280030012002e0f08084801300140748001001e00b2003c005000e050c004800303bd0026003800d000a000c000862b001626dc11689c3001227ba006c00d0006002c73189ec801b002c003800303be0012005c0050286001a004c2650b5e0da2003ca91001a000400484290016001400980b5088a) (ReplayFast.packedGroup 1 0x1200140018001000e050c4f24009800e2c5c000c0090002113412e80050006002a004c001078a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20489 : (runProg 6 (evenMask 217) (s20489,get4 s20489 0) p20489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h68 h72 h80 h88 h103 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u104 := (R u88 (R u72 (R u68 Z398 68) 72) 88)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s20489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1393,(R Z5353 u84 84),Z1393,Z1393⟩,⟨(R u109 Z2322 109),(R Z6619 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3472,Z7793,Z3472,Z3472⟩⟩,⟨⟨Z472,Z4936,Z472,Z472⟩,⟨(R u29 Z1556 29),(R (R Z5521 u87 87) u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z7029 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3726⟩,⟨⟨(R u68 Z600 68),Z5045,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u109 Z1906 109),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2763 120),Z7314,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4083⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5145 u60 60) u96 96) u124 124),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2199,(R Z6136 u71 71),Z2199,Z2199⟩,⟨Z3181,Z7600,Z3181,Z3181⟩,(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1418,(R Z5397 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2339 45),Z6676,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3542,Z7820,Z3542,Z3542⟩⟩,⟨⟨Z503,(R Z4960 u86 86),Z503,Z503⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7094 u71 71),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3771⟩,⟨⟨Z689,(R (R Z5074 u84 84) u87 87),Z689,Z689⟩,⟨(R u39 Z1981 39),(R Z5746 u96 96),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7494,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩,(R Z4128 u84 84)⟩,⟨⟨Z1165,(R (R Z5184 u60 60) u124 124),Z1165,Z1165⟩,⟨Z2239,Z6357,Z2239,Z2239⟩,⟨Z3258,Z7696,Z3258,Z3258⟩,(R Z4344 u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4704,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1475 29),(R (R (R Z5440 u60 60) u86 86) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6952 u70 70),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3613⟩,⟨⟨Z536,(R Z4980 u96 96),Z536,Z536⟩,⟨Z1762,Z5608,Z1762,Z1762⟩,⟨(R u49 Z2577 49),(R (R Z7146 u71 71) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3866⟩,⟨⟨(R u16 Z781 16),(R Z5096 u86 86),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u45 Z2084 45),Z5809,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,Z7526,Z2992,Z2992⟩,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z1315,(R Z5230 u87 87),Z1315,Z1315⟩,⟨(R Z2267 u60 60),Z6440,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3318,Z7740,Z3318,Z3318⟩,(R (R (R Z4412 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4911,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1502 29),(R (R (R Z5478 u60 60) u86 86) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u16 Z2454 16),(R Z6995 u70 70),(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3672⟩,⟨⟨Z560,(R (R (R Z5009 u60 60) u96 96) u124 124),Z560,Z560⟩,⟨Z1826,(R Z5654 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z7208,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4050⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5117,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2162,(R (R Z5866 u60 60) u124 124),Z2162,Z2162⟩,⟨Z3044,Z7548,Z3044,Z3044⟩,Z4227⟩,⟨⟨Z1356,(R (R Z5282 u60 60) u124 124),Z1356,Z1356⟩,⟨(R Z2293 u124 124),Z6566,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3420,Z7767,Z3420,Z3420⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4556,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1400,(R (R Z5364 u84 84) u96 96),Z1400,Z1400⟩,⟨(R u109 Z2326 109),Z6632,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3503,(R Z7800 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z481,(R (R Z4941 u84 84) u96 96),Z481,Z481⟩,⟨(R u29 Z1567 29),(R (R Z5533 u87 87) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z7054 u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3733⟩,⟨⟨Z607,Z5050,Z607,Z607⟩,⟨Z1936,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1936,Z1936⟩,⟨(R u120 Z2774 120),Z7363,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4096⟩,⟨⟨Z993,Z5152,Z993,Z993⟩,⟨Z2210,(R Z6146 u71 71),Z2210,Z2210⟩,⟨Z3206,(R Z7608 u104 104),Z3206,Z3206⟩,(R (R (R Z4302 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4664 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1425,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1425,Z1425⟩,⟨(R u109 Z2359 109),Z6704,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3564,Z7832,Z3564,Z3564⟩⟩,⟨⟨Z508,(R Z4965 u86 86),Z508,Z508⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5580 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7102 u71 71),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3797⟩,⟨⟨(R Z720 u80 80),(R Z5078 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u39 Z1987 39),Z5756,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),Z7513,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4138⟩,⟨⟨(R Z1172 u24 24),(R (R Z5191 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2243,(R Z6369 u104 104),Z2243,Z2243⟩,⟨Z3263,(R Z7711 u104 104),Z3263,Z3263⟩,(R Z4352 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4724 u60 60) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1485 93),(R (R (R Z5451 u60 60) u86 86) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6958 u70 70),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3618⟩,⟨⟨Z542,Z4990,Z542,Z542⟩,⟨Z1789,(R (R Z5622 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z7152 u71 71),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3875⟩,⟨⟨(R u16 Z789 16),(R Z5101 u86 86),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z2136,Z5816,Z2136,Z2136⟩,⟨(R Z2996 u124 124),Z7533,(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4190 u84 84)⟩,⟨⟨Z1323,Z5242,Z1323,Z1323⟩,⟨Z2272,Z6520,Z2272,Z2272⟩,⟨Z3328,(R Z7746 u104 104),Z3328,Z3328⟩,(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u39 Z315 39),(R (R Z4918 u60 60) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1506 29),(R (R (R Z5491 u60 60) u86 86) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2473,(R Z7004 u70 70),Z2473,Z2473⟩,Z3684⟩,⟨⟨Z565,Z5016,Z565,Z565⟩,⟨Z1835,(R Z5662 u96 96),Z1835,Z1835⟩,⟨(R (R Z2650 u56 56) u60 60),Z7242,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z4056⟩,⟨⟨Z907,(R Z5127 u96 96),Z907,Z907⟩,⟨Z2177,(R (R Z6032 u70 70) u71 71),Z2177,Z2177⟩,⟨(R Z3049 u124 124),Z7557,(R Z3049 u124 124),(R Z3049 u124 124)⟩,Z4235⟩,⟨⟨Z1360,Z5305,Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z6580,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3430,(R Z7773 u104 104),Z3430,Z3430⟩,(R (R Z4504 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1408,(R (R Z5371 u84 84) u96 96),Z1408,Z1408⟩,⟨(R u45 Z2331 45),Z6650,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3527,(R Z7807 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z492,(R Z4946 u84 84),Z492,Z492⟩,⟨(R u93 Z1592 93),(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R Z7086 u71 71),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3741⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5057 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1945,(R (R (R Z5735 u60 60) u96 96) u124 124),Z1945,Z1945⟩,⟨(R u39 Z2807 39),(R Z7371 u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R Z4111 u60 60) u124 124)⟩,⟨⟨Z1042,Z5160,Z1042,Z1042⟩,⟨Z2223,(R Z6156 u71 71),Z2223,Z2223⟩,⟨Z3211,Z7623,Z3211,Z3211⟩,(R Z4319 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4682 u60 60) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1438 u60 60),(R (R (R Z5415 u60 60) u84 84) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2363 109),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3578,Z7841,Z3578,Z3578⟩⟩,⟨⟨Z512,(R Z4970 u87 87),Z512,Z512⟩,⟨Z1735,(R (R Z5595 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z7134 u71 71),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3823⟩,⟨⟨(R u16 Z730 16),(R Z5083 u84 84),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u39 Z1998 39),(R (R Z5780 u60 60) u124 124),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2963,Z7518,Z2963,Z2963⟩,Z4150⟩,⟨⟨(R u93 Z1281 93),(R Z5198 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2249,Z6382,Z2249,Z2249⟩,⟨Z3274,Z7722,Z3274,Z3274⟩,(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4730,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u93 Z1489 93),(R (R Z5458 u86 86) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R Z6966 u70 70),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩,⟨⟨Z547,Z4997,Z547,Z547⟩,⟨Z1815,Z5642,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z7163 u71 71),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3879⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z5108 u87 87),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z2152,Z5846,Z2152,Z2152⟩,⟨Z3012,Z7538,Z3012,Z3012⟩,Z4203⟩,⟨⟨Z1333,(R Z5259 u96 96),Z1333,Z1333⟩,⟨Z2279,(R Z6540 u104 104),Z2279,Z2279⟩,⟨Z3372,Z7751,Z3372,Z3372⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4922 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1510 29),(R Z5501 u86 86),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7012 u70 70) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3708⟩,⟨⟨(R u16 Z572 16),(R (R Z5026 u60 60) u124 124),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u68 Z1859 68),(R (R Z5690 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2682 49),(R Z7265 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4064 u86 86)⟩,⟨⟨(R Z933 u84 84),Z5133,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2184,(R Z6084 u70 70),Z2184,Z2184⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7563,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z1370,(R (R Z5322 u84 84) u86 86),Z1370,Z1370⟩,⟨(R u109 Z2314 109),Z6588,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,Z7779,Z3455,Z3455⟩,(R Z4527 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4604,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1413,(R Z5377 u84 84),Z1413,Z1413⟩,⟨(R u45 Z2335 45),Z6658,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3533,(R Z7811 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z498,(R Z4954 u86 86),Z498,Z498⟩,⟨(R Z1628 u24 24),(R Z5554 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2521 113),(R Z7090 u71 71),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3762⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5063,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5741 u96 96),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7395,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,Z4118⟩,⟨⟨(R Z1117 u24 24),(R (R Z5175 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2235,Z6230,Z2235,Z2235⟩,⟨Z3235,Z7630,Z3235,Z3235⟩,(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4699 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5426 u86 86) u87 87),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2383 45),(R Z6948 u70 70),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3593,Z7850,Z3593,Z3593⟩⟩,⟨⟨Z525,(R (R (R Z4976 u60 60) u87 87) u124 124),Z525,Z525⟩,⟨Z1756,(R Z5603 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R Z7140 u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩,⟨⟨(R Z773 u80 80),(R Z5089 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u39 Z2032 39),(R (R Z5799 u60 60) u124 124),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2979,Z7522,Z2979,Z2979⟩,Z4163⟩,⟨⟨Z1307,(R (R Z5211 u86 86) u96 96),Z1307,Z1307⟩,⟨Z2260,(R Z6420 u104 104),Z2260,Z2260⟩,⟨(R u120 Z3298 120),(R Z7733 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩,(R Z4382 u87 87)⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),(R Z4907 u87 87),(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u93 Z1495 93),(R (R Z5463 u86 86) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z6987 u70 70),Z2435,Z2435⟩,Z3642⟩,⟨⟨Z555,(R Z5003 u96 96),Z555,Z555⟩,⟨Z1820,(R (R Z5650 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z7202,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5113 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2158,(R (R Z5854 u60 60) u124 124),Z2158,Z2158⟩,⟨Z3037,(R Z7542 u104 104),Z3037,Z3037⟩,Z4214⟩,⟨⟨Z1349,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1349,Z1349⟩,⟨(R Z2289 u124 124),Z6552,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3382,Z7757,Z3382,Z3382⟩,Z4467⟩⟩,⟨⟨⟨Z455,Z4927,Z455,Z455⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5508 u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2494 49),(R Z7022 u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3718⟩,⟨⟨(R u16 Z584 16),(R (R Z5039 u60 60) u124 124),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1871,(R (R Z5705 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2752,Z7309,Z2752,Z2752⟩,Z4074⟩,⟨⟨Z944,(R Z5138 u96 96),Z944,Z944⟩,⟨Z2188,(R Z6115 u71 71),Z2188,Z2188⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7585,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4262 u84 84)⟩,⟨⟨Z1384,(R Z5345 u84 84),Z1384,Z1384⟩,⟨(R u109 Z2318 109),(R Z6610 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3464,Z7785,Z3464,Z3464⟩,(R Z4536 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4546 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1394,(R Z5358 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R Z6620 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,Z7795,Z3489,Z3489⟩⟩,⟨⟨Z475,(R (R Z4938 u84 84) u87 87),Z475,Z475⟩,⟨(R u29 Z1557 29),(R Z5527 u87 87),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),(R Z7030 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3729⟩,⟨⟨Z601,Z5046,Z601,Z601⟩,⟨(R u109 Z1917 109),(R Z5718 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z7316,Z2768,Z2768⟩,Z4087⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5146 u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2204,(R (R Z6138 u71 71) u104 104),Z2204,Z2204⟩,⟨Z3182,Z7604,Z3182,Z3182⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨Z35,Z4655,Z35,Z35⟩,⟨Z1419,(R Z5398 u84 84),Z1419,Z1419⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3543,Z7824,Z3543,Z3543⟩⟩,⟨⟨Z504,(R Z4961 u86 86),Z504,Z504⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5576 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7096 u71 71),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3773⟩,⟨⟨Z696,(R Z5075 u84 84),Z696,Z696⟩,⟨(R u39 Z1983 39),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7495,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩,(R Z4130 u86 86)⟩,⟨⟨Z1167,Z5185,Z1167,Z1167⟩,⟨Z2240,Z6359,Z2240,Z2240⟩,⟨Z3259,(R Z7697 u104 104),Z3259,Z3259⟩,(R Z4346 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4706,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1477 29),(R Z5441 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),(R Z6953 u70 70),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3614⟩,⟨⟨Z537,Z4981,Z537,Z537⟩,⟨Z1763,(R (R Z5614 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2578 49),(R (R Z7147 u71 71) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3868⟩,⟨⟨(R u16 Z783 16),(R Z5097 u86 86),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u109 Z2110 109),Z5810,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2993 u124 124),Z7527,(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z1316,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1316,Z1316⟩,⟨(R Z2268 u60 60),Z6448,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3319,(R Z7741 u104 104),Z3319,Z3319⟩,(R Z4418 u87 87)⟩⟩,⟨⟨⟨Z267,Z4912,Z267,Z267⟩,⟨(R u29 Z1503 29),(R Z5479 u86 86),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u16 Z2455 16),(R Z6996 u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3675⟩,⟨⟨Z561,(R Z5010 u96 96),Z561,Z561⟩,⟨Z1829,(R Z5656 u96 96),Z1829,Z1829⟩,⟨Z2626,Z7209,Z2626,Z2626⟩,Z4052⟩,⟨⟨Z894,Z5122,Z894,Z894⟩,⟨Z2166,(R (R Z5867 u60 60) u124 124),Z2166,Z2166⟩,⟨(R Z3046 u124 124),Z7551,(R Z3046 u124 124),(R Z3046 u124 124)⟩,Z4228⟩,⟨⟨Z1357,(R (R Z5295 u60 60) u124 124),Z1357,Z1357⟩,⟨(R Z2294 u124 124),Z6568,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3422,(R Z7769 u104 104),Z3422,Z3422⟩,Z4495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4579 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1403,(R (R Z5366 u84 84) u96 96),Z1403,Z1403⟩,⟨(R u109 Z2328 109),Z6636,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3505,(R Z7802 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z486,(R Z4942 u84 84),Z486,Z486⟩,⟨(R u29 Z1568 29),(R (R Z5535 u87 87) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R Z7082 u71 71),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩,⟨⟨(R u68 Z611 68),(R (R Z5054 u60 60) u124 124),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1937,(R Z5724 u96 96),Z1937,Z1937⟩,⟨(R Z2785 u86 86),Z7364,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z4102⟩,⟨⟨Z998,(R (R Z5154 u60 60) u124 124),Z998,Z998⟩,⟨Z2211,(R Z6148 u71 71),Z2211,Z2211⟩,⟨Z3207,(R Z7610 u104 104),Z3207,Z3207⟩,(R (R (R Z4303 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4667,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1427,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1427,Z1427⟩,⟨(R u109 Z2360 109),Z6709,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3566,Z7833,Z3566,Z3566⟩⟩,⟨⟨Z509,(R Z4967 u87 87),Z509,Z509⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5584 u60 60) u87 87) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7103 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3799⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z5079 u84 84),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u39 Z1989 39),(R (R Z5758 u60 60) u124 124),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2942,(R Z7514 u104 104),Z2942,Z2942⟩,(R Z4146 u96 96)⟩,⟨⟨Z1174,Z5192,Z1174,Z1174⟩,⟨Z2244,(R Z6370 u104 104),Z2244,Z2244⟩,⟨Z3264,Z7718,Z3264,Z3264⟩,(R (R (R Z4358 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4726 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1486 93),(R (R Z5454 u86 86) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R Z6961 u70 70),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3619⟩,⟨⟨Z543,Z4992,Z543,Z543⟩,⟨(R Z1812 u103 103),Z5624,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),(R Z7158 u71 71),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3876⟩,⟨⟨(R u16 Z790 16),(R Z5103 u87 87),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z2145,(R (R Z5840 u60 60) u124 124),Z2145,Z2145⟩,⟨(R Z2998 u124 124),Z7534,(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4194 u86 86)⟩,⟨⟨Z1327,(R (R Z5244 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2273,Z6532,Z2273,Z2273⟩,⟨Z3333,(R Z7747 u104 104),Z3333,Z3333⟩,Z4435⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4919,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1507 29),(R Z5493 u86 86),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u104 104),(R (R Z7009 u70 70) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3691⟩,⟨⟨(R u16 Z566 16),(R (R Z5018 u60 60) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u68 Z1848 68),(R (R Z5669 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2652 u60 60),Z7245,(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R Z4058 u84 84)⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z5129,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2178,(R Z6036 u70 70),Z2178,Z2178⟩,⟨(R Z3050 u124 124),Z7559,(R Z3050 u124 124),(R Z3050 u124 124)⟩,Z4236⟩,⟨⟨Z1362,Z5306,Z1362,Z1362⟩,⟨(R u45 Z2303 45),Z6582,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3451,(R Z7774 u104 104),Z3451,Z3451⟩,Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4599,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1409,(R (R Z5372 u84 84) u96 96),Z1409,Z1409⟩,⟨(R u45 Z2332 45),Z6652,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3528,(R Z7808 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z495,(R Z4947 u84 84),Z495,Z495⟩,⟨(R u93 Z1595 93),(R (R Z5540 u87 87) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2517 113),(R (R Z7087 u71 71) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5058 u86 86),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1967,(R Z5737 u96 96),Z1967,Z1967⟩,⟨(R u120 Z2815 120),Z7377,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2224,Z6196,Z2224,Z2224⟩,⟨Z3232,Z7625,Z3232,Z3232⟩,(R Z4322 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4683 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1442,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1442,Z1442⟩,⟨(R u109 Z2364 109),(R (R Z6900 u70 70) u71 71),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3581,Z7844,Z3581,Z3581⟩⟩,⟨⟨Z516,(R Z4972 u87 87),Z516,Z516⟩,⟨Z1736,Z5597,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R (R Z7137 u71 71) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩,⟨⟨Z750,(R (R (R Z5085 u60 60) u84 84) u124 124),Z750,Z750⟩,⟨(R u39 Z1999 39),(R (R Z5786 u60 60) u124 124),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2965,Z7519,Z2965,Z2965⟩,Z4152⟩,⟨⟨(R u93 Z1286 93),(R Z5199 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2253,Z6400,Z2253,Z2253⟩,⟨Z3280,Z7725,Z3280,Z3280⟩,(R Z4367 u86 86)⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4731,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u93 Z1490 93),(R (R Z5459 u86 86) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z6970 u70 70),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3635⟩,⟨⟨Z548,(R (R Z4999 u60 60) u124 124),Z548,Z548⟩,⟨(R Z1817 u103 103),(R (R Z5644 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R Z7165 u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3880⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5109 u87 87),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z2154,(R (R Z5850 u60 60) u124 124),Z2154,Z2154⟩,⟨Z3016,(R Z7539 u104 104),Z3016,Z3016⟩,(R Z4210 u96 96)⟩,⟨⟨Z1345,(R Z5261 u96 96),Z1345,Z1345⟩,⟨Z2281,Z6543,Z2281,Z2281⟩,⟨Z3373,Z7753,Z3373,Z3373⟩,Z4451⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4923 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1532 93),(R Z5502 u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7013 u70 70) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3710⟩,⟨⟨Z575,Z5027,Z575,Z575⟩,⟨(R u68 Z1860 68),(R (R Z5695 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2708 113),(R Z7271 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4066 u87 87)⟩,⟨⟨(R Z934 u86 86),(R (R Z5135 u60 60) u124 124),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2185,(R Z6088 u70 70),Z2185,Z2185⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7580 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4246⟩,⟨⟨Z1374,(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),Z1374,Z1374⟩,⟨(R u109 Z2315 109),Z6600,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,Z7781,Z3456,Z3456⟩,(R Z4528 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4610 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1414,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2336 45),Z6660,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3536,(R Z7813 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z499,(R (R Z4955 u86 86) u96 96),Z499,Z499⟩,⟨Z1659,(R (R (R Z5556 u60 60) u87 87) u124 124),Z1659,Z1659⟩,⟨Z2522,(R Z7091 u71 71),Z2522,Z2522⟩,Z3763⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5742 u96 96),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7490,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,Z4122⟩,⟨⟨(R Z1119 u24 24),Z5176,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2236,Z6232,Z2236,Z2236⟩,⟨Z3237,Z7688,Z3237,Z3237⟩,(R Z4334 u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4700 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6949 u70 70),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3594⟩,⟨⟨Z531,(R Z4977 u87 87),Z531,Z531⟩,⟨Z1759,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R Z7142 u71 71),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3856⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R Z5091 u86 86) u96 96),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u39 Z2035 39),Z5800,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2989,(R Z7523 u104 104),Z2989,Z2989⟩,Z4164⟩,⟨⟨Z1309,(R Z5217 u86 86),Z1309,Z1309⟩,⟨Z2264,Z6424,Z2264,Z2264⟩,⟨(R u120 Z3304 120),Z7734,(R u120 Z3304 120),(R u120 Z3304 120)⟩,(R Z4395 u87 87)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4908,(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨(R u93 Z1497 93),(R Z5468 u86 86),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2442 16),(R Z6990 u70 70),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3644⟩,⟨⟨Z556,(R Z5005 u96 96),Z556,Z556⟩,⟨Z1821,(R (R Z5651 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z7204,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5114 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2159,(R (R Z5860 u60 60) u124 124),Z2159,Z2159⟩,⟨Z3038,(R Z7543 u104 104),Z3038,Z3038⟩,Z4218⟩,⟨⟨Z1353,(R Z5266 u96 96),Z1353,Z1353⟩,⟨Z2290,Z6554,Z2290,Z2290⟩,⟨Z3384,Z7761,Z3384,Z3384⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z459,Z4928,Z459,Z459⟩,⟨Z1553,(R (R Z5510 u87 87) u96 96),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z7025 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩,⟨⟨(R u68 Z593 68),Z5040,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5706 u60 60) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2754,Z7310,Z2754,Z2754⟩,(R Z4078 u96 96)⟩,⟨⟨Z960,(R Z5139 u96 96),Z960,Z960⟩,⟨Z2189,(R Z6130 u71 71),Z2189,Z2189⟩,⟨Z3158,Z7587,Z3158,Z3158⟩,(R Z4266 u84 84)⟩,⟨⟨Z1385,(R Z5347 u84 84),Z1385,Z1385⟩,⟨(R u109 Z2319 109),(R Z6612 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3465,Z7786,Z3465,Z3465⟩,(R (R (R Z4541 u60 60) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4547 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1395,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2324 109),(R Z6624 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,(R Z7797 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z478,(R Z4939 u84 84),Z478,Z478⟩,⟨(R u29 Z1564 29),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z7033 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3730⟩,⟨⟨(R u68 Z605 68),(R (R Z5048 u60 60) u124 124),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1924,(R Z5719 u96 96),Z1924,Z1924⟩,⟨(R u120 Z2771 120),Z7346,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4088⟩,⟨⟨(R Z986 u84 84),(R Z5147 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2207,(R (R Z6139 u71 71) u104 104),Z2207,Z2207⟩,⟨Z3183,(R Z7606 u104 104),Z3183,Z3183⟩,(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1421,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1421,Z1421⟩,⟨(R u109 Z2357 109),Z6692,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3559,Z7825,Z3559,Z3559⟩⟩,⟨⟨Z506,(R (R (R Z4963 u60 60) u86 86) u124 124),Z506,Z506⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5578 u60 60) u87 87) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7098 u71 71),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3793⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z5076 u84 84),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u39 Z1984 39),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z7496,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩,(R Z4132 u86 86)⟩,⟨⟨(R Z1169 u24 24),Z5186,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2241,Z6365,Z2241,Z2241⟩,⟨Z3260,(R Z7706 u104 104),Z3260,Z3260⟩,(R Z4350 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4722 u60 60) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u29 Z1483 29),(R Z5442 u86 86),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R Z6954 u70 70),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3615⟩,⟨⟨Z539,Z4986,Z539,Z539⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z7149 u71 71) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3873⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5099 u60 60) u86 86) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u109 Z2116 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2994 u124 124),(R Z7531 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z1321,(R Z5234 u87 87),Z1321,Z1321⟩,⟨Z2269,Z6496,Z2269,Z2269⟩,⟨Z3320,(R Z7742 u104 104),Z3320,Z3320⟩,Z4422⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4915,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1504 29),(R Z5480 u86 86),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2456,(R Z7000 u70 70),Z2456,Z2456⟩,Z3677⟩,⟨⟨Z562,(R Z5011 u96 96),Z562,Z562⟩,⟨Z1830,(R Z5658 u96 96),Z1830,Z1830⟩,⟨Z2628,Z7211,Z2628,Z2628⟩,Z4054⟩,⟨⟨Z895,(R (R Z5124 u60 60) u124 124),Z895,Z895⟩,⟨Z2175,Z5868,Z2175,Z2175⟩,⟨(R Z3047 u124 124),Z7552,(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4231⟩,⟨⟨Z1358,(R (R Z5300 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R Z6570 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3424,(R Z7770 u104 104),Z3424,Z3424⟩,(R (R Z4502 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4580 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1406,(R (R Z5368 u84 84) u96 96),Z1406,Z1406⟩,⟨Z2329,Z6640,Z2329,Z2329⟩,⟨Z3506,(R Z7803 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z488,(R Z4943 u84 84),Z488,Z488⟩,⟨(R u29 Z1569 29),(R (R Z5536 u87 87) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),(R Z7084 u71 71),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3737⟩,⟨⟨(R Z614 u80 80),(R (R Z5055 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1940,(R Z5732 u96 96),Z1940,Z1940⟩,⟨Z2787,Z7367,Z2787,Z2787⟩,Z4104⟩,⟨⟨Z1004,Z5155,Z1004,Z1004⟩,⟨Z2212,(R Z6150 u71 71),Z2212,Z2212⟩,⟨Z3208,(R Z7611 u104 104),Z3208,Z3208⟩,(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4668,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1430,(R Z5410 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2361 109),Z6712,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3570,Z7835,Z3570,Z3570⟩⟩,⟨⟨Z510,(R (R Z4968 u87 87) u96 96),Z510,Z510⟩,⟨Z1723,(R (R (R Z5585 u60 60) u87 87) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R Z7106 u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3800⟩,⟨⟨Z724,(R Z5081 u84 84),Z724,Z724⟩,⟨(R u39 Z1990 39),(R (R Z5771 u60 60) u124 124),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2946,Z7516,Z2946,Z2946⟩,(R Z4147 u96 96)⟩,⟨⟨(R u29 Z1255 29),(R (R Z5194 u84 84) u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2246,(R Z6371 u104 104),Z2246,Z2246⟩,⟨Z3267,Z7719,Z3267,Z3267⟩,(R (R (R Z4359 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4727 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1487 93),(R (R Z5455 u86 86) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z6962 u70 70),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3620⟩,⟨⟨Z544,Z4993,Z544,Z544⟩,⟨(R Z1813 u103 103),(R (R Z5635 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),(R Z7160 u71 71),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3877⟩,⟨⟨(R u16 Z793 16),(R (R Z5104 u87 87) u96 96),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z2150,Z5841,Z2150,Z2150⟩,⟨Z2999,Z7535,Z2999,Z2999⟩,(R Z4195 u86 86)⟩,⟨⟨Z1329,Z5253,Z1329,Z1329⟩,⟨Z2275,Z6536,Z2275,Z2275⟩,⟨Z3337,Z7748,Z3337,Z3337⟩,Z4444⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4920,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1508 29),(R (R (R Z5496 u60 60) u86 86) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7010 u70 70) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3694⟩,⟨⟨Z569,Z5022,Z569,Z569⟩,⟨(R u68 Z1853 68),Z5675,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2653 u56 56) u60 60),Z7246,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,(R Z4062 u86 86)⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5131,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2182,(R Z6068 u70 70),Z2182,Z2182⟩,⟨Z3051,Z7560,Z3051,Z3051⟩,(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z1368,(R (R Z5310 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u45 Z2312 45),Z6584,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3452,(R Z7775 u104 104),Z3452,Z3452⟩,(R Z4514 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4602,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1410,(R Z5373 u84 84),Z1410,Z1410⟩,⟨(R u45 Z2333 45),Z6654,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3530,(R Z7809 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z496,(R (R (R Z4949 u60 60) u84 84) u124 124),Z496,Z496⟩,⟨(R u16 Z1612 16),(R (R Z5541 u87 87) u96 96),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2518 113),(R Z7088 u71 71),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5060,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1971 u104 104),(R Z5738 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2818 120),Z7385,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4115⟩,⟨⟨Z1114,Z5164,Z1114,Z1114⟩,⟨Z2225,(R Z6203 u104 104),Z2225,Z2225⟩,⟨Z3233,Z7626,Z3233,Z3233⟩,(R (R Z4326 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4684 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5417 u84 84),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u109 Z2365 109),(R Z6916 u70 70),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3589,Z7845,Z3589,Z3589⟩⟩,⟨⟨Z519,(R Z4973 u87 87),Z519,Z519⟩,⟨Z1749,(R Z5599 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2555 113),(R Z7138 u71 71),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3843⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z5087 u84 84),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u39 Z2001 39),(R (R Z5787 u60 60) u124 124),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2970 u60 60),Z7520,(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4154⟩,⟨⟨(R u93 Z1287 93),(R Z5203 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2255,Z6412,Z2255,Z2255⟩,⟨(R u120 Z3292 120),Z7730,(R u120 Z3292 120),(R u120 Z3292 120)⟩,(R Z4370 u87 87)⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4904,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),(R Z6982 u70 70),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3637⟩,⟨⟨Z550,Z5000,Z550,Z550⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R Z7166 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5110 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2156,(R (R Z5851 u60 60) u124 124),Z2156,Z2156⟩,⟨Z3018,(R Z7540 u104 104),Z3018,Z3018⟩,(R Z4211 u96 96)⟩,⟨⟨Z1347,(R Z5262 u96 96),Z1347,Z1347⟩,⟨Z2283,Z6544,Z2283,Z2283⟩,⟨Z3375,Z7754,Z3375,Z3375⟩,(R (R Z4459 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4924,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1533 93),(R (R (R Z5506 u60 60) u86 86) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7015 u70 70) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3715⟩,⟨⟨(R u16 Z577 16),Z5028,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u68 Z1864 68),(R (R Z5699 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2731,Z7285,Z2731,Z2731⟩,(R Z4067 u87 87)⟩,⟨⟨Z936,Z5136,Z936,Z936⟩,⟨Z2186,(R Z6092 u70 70),Z2186,Z2186⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7583,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4247⟩,⟨⟨Z1380,(R (R (R Z5329 u84 84) u87 87) u96 96),Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6606 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,Z7782,Z3458,Z3458⟩,(R Z4534 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4611 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1415,(R Z5385 u84 84),Z1415,Z1415⟩,⟨(R u45 Z2337 45),Z6664,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3538,(R Z7814 u104 104),Z3538,Z3538⟩⟩,⟨⟨Z500,(R Z4957 u86 86),Z500,Z500⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5558 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7092 u71 71),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3765⟩,⟨⟨(R u16 Z682 16),Z5068,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R (R Z5744 u60 60) u96 96) u124 124),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7492,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,Z4124⟩,⟨⟨Z1120,Z5177,Z1120,Z1120⟩,⟨Z2237,Z6256,Z2237,Z2237⟩,⟨Z3254,(R Z7689 u104 104),Z3254,Z3254⟩,(R Z4336 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4702,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z5432 u86 86) u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2385 45),(R Z6950 u70 70),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3595⟩,⟨⟨Z533,(R Z4978 u87 87),Z533,Z533⟩,⟨Z1760,(R Z5606 u96 96),Z1760,Z1760⟩,⟨Z2575,(R Z7144 u71 71),Z2575,Z2575⟩,Z3857⟩,⟨⟨(R u16 Z778 16),(R Z5093 u86 86),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z2041,Z5801,Z2041,Z2041⟩,⟨Z2990,Z7524,Z2990,Z2990⟩,Z4170⟩,⟨⟨Z1310,(R (R (R Z5219 u60 60) u86 86) u124 124),Z1310,Z1310⟩,⟨(R Z2265 u60 60),Z6430,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7735,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩,(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4909,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1499 93),(R (R (R Z5470 u60 60) u86 86) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u16 Z2451 16),(R Z6991 u70 70),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3647⟩,⟨⟨Z557,(R Z5006 u96 96),Z557,Z557⟩,⟨Z1823,Z5652,Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z7206,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5115,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2160,(R (R Z5861 u60 60) u124 124),Z2160,Z2160⟩,⟨Z3042,(R Z7544 u104 104),Z3042,Z3042⟩,Z4219⟩,⟨⟨Z1354,(R (R Z5274 u60 60) u124 124),Z1354,Z1354⟩,⟨(R Z2291 u124 124),Z6556,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3413,Z7762,Z3413,Z3413⟩,Z4474⟩⟩,⟨⟨⟨Z463,(R (R Z4934 u60 60) u124 124),Z463,Z463⟩,⟨(R u29 Z1554 29),(R Z5516 u87 87),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z7026 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3722⟩,⟨⟨Z594,Z5041,Z594,Z594⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5708 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2755 u56 56),Z7311,(R Z2755 u56 56),(R Z2755 u56 56)⟩,(R Z4079 u96 96)⟩,⟨⟨Z962,(R Z5141 u96 96),Z962,Z962⟩,⟨Z2197,(R Z6132 u71 71),Z2197,Z2197⟩,⟨Z3169,(R Z7589 u104 104),Z3169,Z3169⟩,(R (R Z4270 u84 84) u96 96)⟩,⟨⟨Z1390,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2320 109),(R Z6614 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3467,Z7789,Z3467,Z3467⟩,(R (R (R Z4542 u60 60) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4550 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1396,(R (R Z5363 u84 84) u96 96),Z1396,Z1396⟩,⟨(R u109 Z2325 109),(R Z6628 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,(R Z7798 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z480,(R Z4940 u84 84),Z480,Z480⟩,⟨(R u29 Z1566 29),(R Z5531 u87 87),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z7039 u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3732⟩,⟨⟨(R u68 Z606 68),Z5049,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1930,(R Z5720 u96 96),Z1930,Z1930⟩,⟨(R u120 Z2772 120),(R Z7362 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4095⟩,⟨⟨Z991,Z5148,Z991,Z991⟩,⟨Z2209,(R (R Z6140 u71 71) u104 104),Z2209,Z2209⟩,⟨Z3205,(R Z7607 u104 104),Z3205,Z3205⟩,(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4663 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1424,(R Z5403 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2358 109),Z6700,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3563,Z7831,Z3563,Z3563⟩⟩,⟨⟨Z507,(R Z4964 u86 86),Z507,Z507⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7099 u71 71) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z5077 u84 84) u96 96),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u39 Z1986 39),(R Z5752 u96 96),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u49 Z2895 49),Z7497,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4134 u87 87)⟩,⟨⟨(R Z1170 u24 24),(R (R Z5190 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2242,Z6367,Z2242,Z2242⟩,⟨Z3261,(R Z7707 u104 104),Z3261,Z3261⟩,(R Z4351 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4723 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1484 93),(R (R Z5443 u86 86) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6955 u70 70),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3617⟩,⟨⟨Z541,(R (R Z4988 u60 60) u124 124),Z541,Z541⟩,⟨(R u39 Z1770 39),Z5620,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2587 49),(R (R Z7151 u71 71) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3874⟩,⟨⟨(R u16 Z787 16),(R Z5100 u86 86),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u109 Z2122 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2995 u124 124),Z7532,(R Z2995 u124 124),(R Z2995 u124 124)⟩,Z4184⟩,⟨⟨Z1322,(R Z5236 u96 96),Z1322,Z1322⟩,⟨Z2270,Z6508,Z2270,Z2270⟩,⟨Z3323,(R Z7745 u104 104),Z3323,Z3323⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R Z273 u8 8),Z4916,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u29 Z1505 29),(R Z5489 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2467,(R Z7003 u70 70),Z2467,Z2467⟩,Z3682⟩,⟨⟨Z563,Z5014,Z563,Z563⟩,⟨Z1832,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1832,Z1832⟩,⟨(R (R Z2649 u56 56) u60 60),Z7216,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4055⟩,⟨⟨Z896,Z5126,Z896,Z896⟩,⟨Z2176,(R (R Z5872 u60 60) u124 124),Z2176,Z2176⟩,⟨(R Z3048 u124 124),Z7553,(R Z3048 u124 124),(R Z3048 u124 124)⟩,Z4234⟩,⟨⟨Z1359,(R (R Z5304 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u45 Z2298 45),(R Z6572 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3427,(R Z7771 u104 104),Z3427,Z3427⟩,(R (R Z4503 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1407,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2330 45),Z6644,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3512,(R Z7806 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z489,(R Z4945 u84 84),Z489,Z489⟩,⟨(R u93 Z1591 93),(R (R Z5537 u87 87) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z7085 u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3739⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5056,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1943,(R Z5733 u96 96),Z1943,Z1943⟩,⟨(R u39 Z2803 39),(R Z7370 u104 104),(R u39 Z2803 39),(R u39 Z2803 39)⟩,(R (R Z4110 u60 60) u124 124)⟩,⟨⟨(R (R Z1015 u4 4) u24 24),Z5158,(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨Z2218,(R Z6154 u71 71),Z2218,Z2218⟩,⟨Z3209,Z7618,Z3209,Z3209⟩,(R (R Z4314 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4671,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1437 u60 60),(R Z5411 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2362 109),(R (R Z6887 u70 70) u71 71),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3574,Z7836,Z3574,Z3574⟩⟩,⟨⟨Z511,(R Z4969 u87 87),Z511,Z511⟩,⟨Z1733,(R Z5587 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2552 113),(R Z7122 u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3811⟩,⟨⟨(R u16 Z729 16),(R Z5082 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u39 Z1996 39),(R (R Z5776 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2952,Z7517,Z2952,Z2952⟩,(R Z4148 u96 96)⟩,⟨⟨Z1278,(R (R Z5197 u84 84) u96 96),Z1278,Z1278⟩,⟨Z2247,(R Z6372 u104 104),Z2247,Z2247⟩,⟨Z3268,Z7720,Z3268,Z3268⟩,(R Z4362 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4728 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1488 93),(R (R Z5457 u86 86) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R (R Z6963 u70 70) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3632⟩,⟨⟨Z545,Z4996,Z545,Z545⟩,⟨(R Z1814 u103 103),(R (R Z5640 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z7162 u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3878⟩,⟨⟨(R u16 Z796 16),(R Z5106 u87 87),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z2151,(R (R Z5844 u60 60) u124 124),Z2151,Z2151⟩,⟨Z3011,Z7536,Z3011,Z3011⟩,(R Z4198 u87 87)⟩,⟨⟨Z1330,(R (R Z5255 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2277,(R Z6538 u104 104),Z2277,Z2277⟩,⟨Z3339,Z7749,Z3339,Z3339⟩,Z4447⟩⟩,⟨⟨⟨Z406,(R Z4921 u84 84),Z406,Z406⟩,⟨(R u29 Z1509 29),(R (R (R Z5500 u60 60) u86 86) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2484 u80 80),(R (R Z7011 u70 70) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3707⟩,⟨⟨(R u16 Z571 16),Z5023,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u68 Z1854 68),(R (R Z5677 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7256,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R Z4063 u86 86)⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5132,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2183,(R (R Z6072 u70 70) u104 104),Z2183,Z2183⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7562,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z1369,(R (R Z5311 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z6586,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3454,Z7776,Z3454,Z3454⟩,(R Z4518 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1411,(R Z5376 u84 84),Z1411,Z1411⟩,⟨(R u45 Z2334 45),Z6656,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3531,(R Z7810 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z497,(R (R Z4952 u86 86) u87 87),Z497,Z497⟩,⟨(R u16 Z1625 16),(R (R (R Z5548 u60 60) u87 87) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2519 113),(R Z7089 u71 71),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5062 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R (R Z5740 u60 60) u96 96) u124 124),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R (R Z2839 u87 87) u103 103),Z7390,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩,Z4116⟩,⟨⟨(R Z1116 u24 24),Z5172,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2233,Z6208,Z2233,Z2233⟩,⟨Z3234,Z7628,Z3234,Z3234⟩,(R Z4330 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4698 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z5420 u86 86) u87 87) u96 96),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2382,(R Z6946 u70 70),Z2382,Z2382⟩,⟨Z3591,Z7846,Z3591,Z3591⟩⟩,⟨⟨Z522,(R Z4974 u87 87),Z522,Z522⟩,⟨Z1755,(R Z5601 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7139 u71 71),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3847⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R Z5088 u86 86) u87 87),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u39 Z2031 39),Z5797,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2978,Z7521,Z2978,Z2978⟩,Z4156⟩,⟨⟨(R u93 Z1292 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2257,(R Z6418 u104 104),Z2257,Z2257⟩,⟨Z3293,Z7732,Z3293,Z3293⟩,(R (R Z4378 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),(R Z4906 u86 86),(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u93 Z1493 93),(R (R Z5462 u86 86) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),(R (R Z6984 u70 70) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3639⟩,⟨⟨Z551,Z5001,Z551,Z551⟩,⟨Z1819,Z5646,Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R Z7169 u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5112 u60 60) u87 87) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2157,Z5852,Z2157,Z2157⟩,⟨(R Z3023 u60 60),(R Z7541 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R Z4212 u96 96)⟩,⟨⟨Z1348,(R Z5263 u96 96),Z1348,Z1348⟩,⟨Z2286,Z6548,Z2286,Z2286⟩,⟨Z3376,Z7756,Z3376,Z3376⟩,(R (R Z4460 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4926 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1536 93),(R (R (R Z5507 u60 60) u86 86) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),(R Z7017 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3716⟩,⟨⟨(R u16 Z578 16),Z5036,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R Z1865 u104 104),Z5701,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,Z7286,Z2734,Z2734⟩,Z4070⟩,⟨⟨Z941,Z5137,Z941,Z941⟩,⟨Z2187,(R Z6113 u71 71),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7584,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4256 u84 84) u86 86)⟩,⟨⟨Z1382,(R (R Z5335 u84 84) u87 87),Z1382,Z1382⟩,⟨(R u109 Z2317 109),(R Z6608 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,Z7784,Z3463,Z3463⟩,(R Z4535 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4612 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1416,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1416,Z1416⟩,⟨(R u45 Z2338 45),Z6674,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3540,(R Z7816 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z502,(R Z4959 u86 86),Z502,Z502⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5569 u60 60) u87 87) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7093 u71 71),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3767⟩,⟨⟨Z688,(R (R Z5070 u60 60) u124 124),Z688,Z688⟩,⟨(R u39 Z1978 39),(R Z5745 u96 96),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7493 u104 104),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,(R Z4126 u84 84)⟩,⟨⟨Z1160,(R (R Z5180 u60 60) u124 124),Z1160,Z1160⟩,⟨Z2238,Z6292,Z2238,Z2238⟩,⟨Z3255,Z7692,Z3255,Z3255⟩,(R Z4343 u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4703,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1473 29),(R Z5438 u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R (R Z6951 u70 70) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3596⟩,⟨⟨Z534,Z4979,Z534,Z534⟩,⟨Z1761,(R Z5607 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R (R Z7145 u71 71) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3861⟩,⟨⟨(R u16 Z780 16),(R Z5095 u86 86),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5808 u60 60) u124 124),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2991,Z7525,Z2991,Z2991⟩,Z4172⟩,⟨⟨Z1311,(R Z5226 u87 87),Z1311,Z1311⟩,⟨(R Z2266 u60 60),Z6436,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3317,Z7738,Z3317,Z3317⟩,(R (R (R Z4411 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4910 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1501 29),(R Z5474 u86 86),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2453 16),(R Z6994 u70 70),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3649⟩,⟨⟨Z559,(R Z5007 u96 96),Z559,Z559⟩,⟨Z1824,(R Z5653 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z7207 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5116 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2161,Z5862,Z2161,Z2161⟩,⟨Z3043,Z7546,Z3043,Z3043⟩,Z4220⟩,⟨⟨Z1355,Z5280,Z1355,Z1355⟩,⟨(R Z2292 u124 124),Z6560,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3417,Z7766,Z3417,Z3417⟩,Z4487⟩⟩,⟨⟨⟨Z471,Z4935,Z471,Z471⟩,⟨(R u29 Z1555 29),(R (R (R Z5518 u60 60) u87 87) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z7027 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3725⟩,⟨⟨(R u68 Z599 68),(R (R Z5044 u60 60) u124 124),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u109 Z1905 109),(R Z5711 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2762 120),(R Z7312 u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R Z4080 u96 96)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5143 u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2198,(R Z6134 u71 71),Z2198,Z2198⟩,⟨Z3180,Z7592,Z3180,Z3180⟩,(R Z4274 u84 84)⟩,⟨⟨Z1392,(R (R Z5352 u84 84) u96 96),Z1392,Z1392⟩,⟨(R u109 Z2321 109),(R Z6616 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3471,Z7792,Z3471,Z3471⟩,(R (R (R Z4543 u60 60) u96 96) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20489 ok20489)
